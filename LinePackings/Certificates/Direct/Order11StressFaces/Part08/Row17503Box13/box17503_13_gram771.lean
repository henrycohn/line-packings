module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram770_left.bind (run row17503Orientation.signs 8 0x91a4a28582a5a385a28582a5a285408153a884a582a5a985a385a285))).map Grid.toRows)
private def box17503_13_gram771_run0 : Option (Grid 11) := box17503_13_gram771_run0Rows.map Grid.ofRows
private theorem box17503_13_gram771_run0_eq : (box17503_13_gram770_left.bind (run row17503Orientation.signs 8 0x91a4a28582a5a385a28582a5a285408153a884a582a5a985a385a285)) = box17503_13_gram771_run0 := by decide +kernel

private def box17503_13_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram771_run0.bind (run row17503Orientation.signs 6 0x91a4a28582a5a385a28582a5))).map Grid.toRows)
private def box17503_13_gram771_run8 : Option (Grid 11) := box17503_13_gram771_run8Rows.map Grid.ofRows
private theorem box17503_13_gram771_run8_eq : (box17503_13_gram771_run0.bind (run row17503Orientation.signs 6 0x91a4a28582a5a385a28582a5)) = box17503_13_gram771_run8 := by decide +kernel

private theorem box17503_13_gram771_run : box17503_13_gram770_left.bind (run row17503Orientation.signs 14 0x91a4a28582a5a385a28582a5a285408153a884a582a5a985a385a285) = box17503_13_gram771_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91a4a28582a5a385a28582a5a285408153a884a582a5a985a385a285 box17503_13_gram771_run0_eq (box17503_13_gram771_run8_eq)

private def box17503_13_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram771_run8 0 0 1 8 (55969914769670) false).map Grid.toRows)
private def box17503_13_gram771_left : Option (Grid 11) := box17503_13_gram771_leftRows.map Grid.ofRows
private theorem box17503_13_gram771_left_eq : splitChild? row17503Orientation.signs box17503_13_gram771_run8 0 0 1 8 (55969914769670) false = box17503_13_gram771_left := by decide +kernel

private def box17503_13_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram771_run8 0 0 1 8 (55969914769670) true).map Grid.toRows)
private def box17503_13_gram771_right : Option (Grid 11) := box17503_13_gram771_rightRows.map Grid.ofRows
private theorem box17503_13_gram771_right_eq : splitChild? row17503Orientation.signs box17503_13_gram771_run8 0 0 1 8 (55969914769670) true = box17503_13_gram771_right := by decide +kernel

private def box17503_13_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram771_left.bind (run row17503Orientation.signs 8 0x91a44031a98043104381908170814081904187312180))).map Grid.toRows)
private def box17503_13_gram772_run0 : Option (Grid 11) := box17503_13_gram772_run0Rows.map Grid.ofRows
private theorem box17503_13_gram772_run0_eq : (box17503_13_gram771_left.bind (run row17503Orientation.signs 8 0x91a44031a98043104381908170814081904187312180)) = box17503_13_gram772_run0 := by decide +kernel

private def box17503_13_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram772_run0.bind (run row17503Orientation.signs 3 0x91a44031a980))).map Grid.toRows)
private def box17503_13_gram772_run8 : Option (Grid 11) := box17503_13_gram772_run8Rows.map Grid.ofRows
private theorem box17503_13_gram772_run8_eq : (box17503_13_gram772_run0.bind (run row17503Orientation.signs 3 0x91a44031a980)) = box17503_13_gram772_run8 := by decide +kernel

private theorem box17503_13_gram772_run : box17503_13_gram771_left.bind (run row17503Orientation.signs 11 0x91a44031a98043104381908170814081904187312180) = box17503_13_gram772_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a44031a98043104381908170814081904187312180 box17503_13_gram772_run0_eq (box17503_13_gram772_run8_eq)

private def box17503_13_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram772_run8 0 0 1 10 (175480232555112) false).map Grid.toRows)
private def box17503_13_gram772_left : Option (Grid 11) := box17503_13_gram772_leftRows.map Grid.ofRows
private theorem box17503_13_gram772_left_eq : splitChild? row17503Orientation.signs box17503_13_gram772_run8 0 0 1 10 (175480232555112) false = box17503_13_gram772_left := by decide +kernel

private def box17503_13_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram772_run8 0 0 1 10 (175480232555112) true).map Grid.toRows)
private def box17503_13_gram772_right : Option (Grid 11) := box17503_13_gram772_rightRows.map Grid.ofRows
private theorem box17503_13_gram772_right_eq : splitChild? row17503Orientation.signs box17503_13_gram772_run8 0 0 1 10 (175480232555112) true = box17503_13_gram772_right := by decide +kernel

private def box17503_13_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram772_left.bind (run row17503Orientation.signs 8 0x908191a48671a980619490814310408184a192a1a071))).map Grid.toRows)
private def box17503_13_gram773_run0 : Option (Grid 11) := box17503_13_gram773_run0Rows.map Grid.ofRows
private theorem box17503_13_gram773_run0_eq : (box17503_13_gram772_left.bind (run row17503Orientation.signs 8 0x908191a48671a980619490814310408184a192a1a071)) = box17503_13_gram773_run0 := by decide +kernel

private def box17503_13_gram773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram773_run0.bind (run row17503Orientation.signs 3 0x908191a48671))).map Grid.toRows)
private def box17503_13_gram773_run8 : Option (Grid 11) := box17503_13_gram773_run8Rows.map Grid.ofRows
private theorem box17503_13_gram773_run8_eq : (box17503_13_gram773_run0.bind (run row17503Orientation.signs 3 0x908191a48671)) = box17503_13_gram773_run8 := by decide +kernel

private theorem box17503_13_gram773_run : box17503_13_gram772_left.bind (run row17503Orientation.signs 11 0x908191a48671a980619490814310408184a192a1a071) = box17503_13_gram773_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x908191a48671a980619490814310408184a192a1a071 box17503_13_gram773_run0_eq (box17503_13_gram773_run8_eq)

private def box17503_13_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram773_run8 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram773_left : Option (Grid 11) := box17503_13_gram773_leftRows.map Grid.ofRows
private theorem box17503_13_gram773_left_eq : splitChild? row17503Orientation.signs box17503_13_gram773_run8 0 0 8 10 (-175480232555113) false = box17503_13_gram773_left := by decide +kernel

private def box17503_13_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram773_run8 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram773_right : Option (Grid 11) := box17503_13_gram773_rightRows.map Grid.ofRows
private theorem box17503_13_gram773_right_eq : splitChild? row17503Orientation.signs box17503_13_gram773_run8 0 0 8 10 (-175480232555113) true = box17503_13_gram773_right := by decide +kernel

private def box17503_13_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram773_left.bind (run row17503Orientation.signs 8 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285a0846084825492a142814081904184a042a064a991a891a4a084408184a0a980))).map Grid.toRows)
private def box17503_13_gram774_run0 : Option (Grid 11) := box17503_13_gram774_run0Rows.map Grid.ofRows
private theorem box17503_13_gram774_run0_eq : (box17503_13_gram773_left.bind (run row17503Orientation.signs 8 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285a0846084825492a142814081904184a042a064a991a891a4a084408184a0a980)) = box17503_13_gram774_run0 := by decide +kernel

private def box17503_13_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram774_run0.bind (run row17503Orientation.signs 8 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285a0846084825492a142814081904184a0))).map Grid.toRows)
private def box17503_13_gram774_run8 : Option (Grid 11) := box17503_13_gram774_run8Rows.map Grid.ofRows
private theorem box17503_13_gram774_run8_eq : (box17503_13_gram774_run0.bind (run row17503Orientation.signs 8 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285a0846084825492a142814081904184a0)) = box17503_13_gram774_run8 := by decide +kernel

private def box17503_13_gram774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram774_run8.bind (run row17503Orientation.signs 8 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285))).map Grid.toRows)
private def box17503_13_gram774_run16 : Option (Grid 11) := box17503_13_gram774_run16Rows.map Grid.ofRows
private theorem box17503_13_gram774_run16_eq : (box17503_13_gram774_run8.bind (run row17503Orientation.signs 8 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285)) = box17503_13_gram774_run16 := by decide +kernel

private def box17503_13_gram774_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram774_run16.bind (run row17503Orientation.signs 8 0x81628642867184a0428021808240612021a9429682a5a2856194a08492814081))).map Grid.toRows)
private def box17503_13_gram774_run24 : Option (Grid 11) := box17503_13_gram774_run24Rows.map Grid.ofRows
private theorem box17503_13_gram774_run24_eq : (box17503_13_gram774_run16.bind (run row17503Orientation.signs 8 0x81628642867184a0428021808240612021a9429682a5a2856194a08492814081)) = box17503_13_gram774_run24 := by decide +kernel

private def box17503_13_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram774_run24.bind (run row17503Orientation.signs 8 0x81628642867184a04280218082406120))).map Grid.toRows)
private def box17503_13_gram774_run32 : Option (Grid 11) := box17503_13_gram774_run32Rows.map Grid.ofRows
private theorem box17503_13_gram774_run32_eq : (box17503_13_gram774_run24.bind (run row17503Orientation.signs 8 0x81628642867184a04280218082406120)) = box17503_13_gram774_run32 := by decide +kernel

private theorem box17503_13_gram774_run : box17503_13_gram773_left.bind (run row17503Orientation.signs 40 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285a0846084825492a142814081904184a042a064a991a891a4a084408184a0a980) = box17503_13_gram774_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285a0846084825492a142814081904184a042a064a991a891a4a084408184a0a980 box17503_13_gram774_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285a0846084825492a142814081904184a0 box17503_13_gram774_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285 box17503_13_gram774_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x81628642867184a0428021808240612021a9429682a5a2856194a08492814081 box17503_13_gram774_run24_eq (box17503_13_gram774_run32_eq))))

def box17503_13_gram774 : Tree 11 := .close 40 0x81628642867184a0428021808240612021a9429682a5a2856194a0849281408184a0a980218082406420429682a5a285a0846084825492a142814081904184a042a064a991a891a4a084408184a0a980
private theorem box17503_13_gram774_checked : box17503_13_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram773_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram774_run (by decide +kernel)

private def box17503_13_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram773_right.bind (run row17503Orientation.signs 2 0x612082a5))).map Grid.toRows)
private def box17503_13_gram775_run0 : Option (Grid 11) := box17503_13_gram775_run0Rows.map Grid.ofRows
private theorem box17503_13_gram775_run0_eq : (box17503_13_gram773_right.bind (run row17503Orientation.signs 2 0x612082a5)) = box17503_13_gram775_run0 := by decide +kernel

private theorem box17503_13_gram775_run : box17503_13_gram773_right.bind (run row17503Orientation.signs 2 0x612082a5) = box17503_13_gram775_run0 :=
  box17503_13_gram775_run0_eq

private def box17503_13_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram775_run0 0 0 1 8 (31925593088901) false).map Grid.toRows)
private def box17503_13_gram775_left : Option (Grid 11) := box17503_13_gram775_leftRows.map Grid.ofRows
private theorem box17503_13_gram775_left_eq : splitChild? row17503Orientation.signs box17503_13_gram775_run0 0 0 1 8 (31925593088901) false = box17503_13_gram775_left := by decide +kernel

private def box17503_13_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram775_run0 0 0 1 8 (31925593088901) true).map Grid.toRows)
private def box17503_13_gram775_right : Option (Grid 11) := box17503_13_gram775_rightRows.map Grid.ofRows
private theorem box17503_13_gram775_right_eq : splitChild? row17503Orientation.signs box17503_13_gram775_run0 0 0 1 8 (31925593088901) true = box17503_13_gram775_right := by decide +kernel

private def box17503_13_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram775_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28592814231403164802180824032404310421032104296648143819281408186718041873184312180))).map Grid.toRows)
private def box17503_13_gram776_run0 : Option (Grid 11) := box17503_13_gram776_run0Rows.map Grid.ofRows
private theorem box17503_13_gram776_run0_eq : (box17503_13_gram775_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28592814231403164802180824032404310421032104296648143819281408186718041873184312180)) = box17503_13_gram776_run0 := by decide +kernel

private def box17503_13_gram776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram776_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a285928142314031648021808240324043104210321042966481))).map Grid.toRows)
private def box17503_13_gram776_run8 : Option (Grid 11) := box17503_13_gram776_run8Rows.map Grid.ofRows
private theorem box17503_13_gram776_run8_eq : (box17503_13_gram776_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a285928142314031648021808240324043104210321042966481)) = box17503_13_gram776_run8 := by decide +kernel

private def box17503_13_gram776_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram776_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2859281423140316480))).map Grid.toRows)
private def box17503_13_gram776_run16 : Option (Grid 11) := box17503_13_gram776_run16Rows.map Grid.ofRows
private theorem box17503_13_gram776_run16_eq : (box17503_13_gram776_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2859281423140316480)) = box17503_13_gram776_run16 := by decide +kernel

private theorem box17503_13_gram776_run : box17503_13_gram775_left.bind (run row17503Orientation.signs 24 0x8420429682a5a28592814231403164802180824032404310421032104296648143819281408186718041873184312180) = box17503_13_gram776_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8420429682a5a28592814231403164802180824032404310421032104296648143819281408186718041873184312180 box17503_13_gram776_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8420429682a5a285928142314031648021808240324043104210321042966481 box17503_13_gram776_run8_eq (box17503_13_gram776_run16_eq))

def box17503_13_gram776 : Tree 11 := .close 24 0x8420429682a5a28592814231403164802180824032404310421032104296648143819281408186718041873184312180
private theorem box17503_13_gram776_checked : box17503_13_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram775_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram776_run (by decide +kernel)

private def box17503_13_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram775_right.bind (run row17503Orientation.signs 8 0x4296648284a042808240429682a592814081a04184316480431064a9a2858254428140818431a9802180431042109081408186718031))).map Grid.toRows)
private def box17503_13_gram777_run0 : Option (Grid 11) := box17503_13_gram777_run0Rows.map Grid.ofRows
private theorem box17503_13_gram777_run0_eq : (box17503_13_gram775_right.bind (run row17503Orientation.signs 8 0x4296648284a042808240429682a592814081a04184316480431064a9a2858254428140818431a9802180431042109081408186718031)) = box17503_13_gram777_run0 := by decide +kernel

private def box17503_13_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram777_run0.bind (run row17503Orientation.signs 8 0x4296648284a042808240429682a592814081a04184316480431064a9a2858254428140818431))).map Grid.toRows)
private def box17503_13_gram777_run8 : Option (Grid 11) := box17503_13_gram777_run8Rows.map Grid.ofRows
private theorem box17503_13_gram777_run8_eq : (box17503_13_gram777_run0.bind (run row17503Orientation.signs 8 0x4296648284a042808240429682a592814081a04184316480431064a9a2858254428140818431)) = box17503_13_gram777_run8 := by decide +kernel

private def box17503_13_gram777_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram777_run8.bind (run row17503Orientation.signs 8 0x4296648284a042808240429682a592814081a0418431))).map Grid.toRows)
private def box17503_13_gram777_run16 : Option (Grid 11) := box17503_13_gram777_run16Rows.map Grid.ofRows
private theorem box17503_13_gram777_run16_eq : (box17503_13_gram777_run8.bind (run row17503Orientation.signs 8 0x4296648284a042808240429682a592814081a0418431)) = box17503_13_gram777_run16 := by decide +kernel

private def box17503_13_gram777_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram777_run16.bind (run row17503Orientation.signs 3 0x4296648284a0))).map Grid.toRows)
private def box17503_13_gram777_run24 : Option (Grid 11) := box17503_13_gram777_run24Rows.map Grid.ofRows
private theorem box17503_13_gram777_run24_eq : (box17503_13_gram777_run16.bind (run row17503Orientation.signs 3 0x4296648284a0)) = box17503_13_gram777_run24 := by decide +kernel

private theorem box17503_13_gram777_run : box17503_13_gram775_right.bind (run row17503Orientation.signs 27 0x4296648284a042808240429682a592814081a04184316480431064a9a2858254428140818431a9802180431042109081408186718031) = box17503_13_gram777_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x4296648284a042808240429682a592814081a04184316480431064a9a2858254428140818431a9802180431042109081408186718031 box17503_13_gram777_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x4296648284a042808240429682a592814081a04184316480431064a9a2858254428140818431 box17503_13_gram777_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x4296648284a042808240429682a592814081a0418431 box17503_13_gram777_run16_eq (box17503_13_gram777_run24_eq)))

def box17503_13_gram777 : Tree 11 := .close 27 0x4296648284a042808240429682a592814081a04184316480431064a9a2858254428140818431a9802180431042109081408186718031
private theorem box17503_13_gram777_checked : box17503_13_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram775_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram777_run (by decide +kernel)

def box17503_13_gram775 : Tree 11 := .split 2 0x612082a5 1 8 (31925593088901) box17503_13_gram776 box17503_13_gram777
private theorem box17503_13_gram775_checked : box17503_13_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram773_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram775_run box17503_13_gram775_left_eq box17503_13_gram775_right_eq box17503_13_gram776_checked box17503_13_gram777_checked

def box17503_13_gram773 : Tree 11 := .split 11 0x908191a48671a980619490814310408184a192a1a071 8 10 (-175480232555113) box17503_13_gram774 box17503_13_gram775
private theorem box17503_13_gram773_checked : box17503_13_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram772_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram773_run box17503_13_gram773_left_eq box17503_13_gram773_right_eq box17503_13_gram774_checked box17503_13_gram775_checked

private def box17503_13_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram772_right.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a38591a470a461948073408184a0a98053a891a870a487a3a071a341a04140314310))).map Grid.toRows)
private def box17503_13_gram778_run0 : Option (Grid 11) := box17503_13_gram778_run0Rows.map Grid.ofRows
private theorem box17503_13_gram778_run0_eq : (box17503_13_gram772_right.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a38591a470a461948073408184a0a98053a891a870a487a3a071a341a04140314310)) = box17503_13_gram778_run0 := by decide +kernel

private def box17503_13_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram778_run0.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a38591a470a461948073408184a0a98053a8))).map Grid.toRows)
private def box17503_13_gram778_run8 : Option (Grid 11) := box17503_13_gram778_run8Rows.map Grid.ofRows
private theorem box17503_13_gram778_run8_eq : (box17503_13_gram778_run0.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a38591a470a461948073408184a0a98053a8)) = box17503_13_gram778_run8 := by decide +kernel

private def box17503_13_gram778_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram778_run8.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a385))).map Grid.toRows)
private def box17503_13_gram778_run16 : Option (Grid 11) := box17503_13_gram778_run16Rows.map Grid.ofRows
private theorem box17503_13_gram778_run16_eq : (box17503_13_gram778_run8.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a385)) = box17503_13_gram778_run16 := by decide +kernel

private def box17503_13_gram778_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram778_run16.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073))).map Grid.toRows)
private def box17503_13_gram778_run24 : Option (Grid 11) := box17503_13_gram778_run24Rows.map Grid.ofRows
private theorem box17503_13_gram778_run24_eq : (box17503_13_gram778_run16.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073)) = box17503_13_gram778_run24 := by decide +kernel

private def box17503_13_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram778_run24.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a9802180))).map Grid.toRows)
private def box17503_13_gram778_run32 : Option (Grid 11) := box17503_13_gram778_run32Rows.map Grid.ofRows
private theorem box17503_13_gram778_run32_eq : (box17503_13_gram778_run24.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a9802180)) = box17503_13_gram778_run32 := by decide +kernel

private def box17503_13_gram778_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram778_run32.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a37483))).map Grid.toRows)
private def box17503_13_gram778_run40 : Option (Grid 11) := box17503_13_gram778_run40Rows.map Grid.ofRows
private theorem box17503_13_gram778_run40_eq : (box17503_13_gram778_run32.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a37483)) = box17503_13_gram778_run40 := by decide +kernel

private def box17503_13_gram778_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram778_run40.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a341))).map Grid.toRows)
private def box17503_13_gram778_run48 : Option (Grid 11) := box17503_13_gram778_run48Rows.map Grid.ofRows
private theorem box17503_13_gram778_run48_eq : (box17503_13_gram778_run40.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a341)) = box17503_13_gram778_run48 := by decide +kernel

private def box17503_13_gram778_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram778_run48.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3))).map Grid.toRows)
private def box17503_13_gram778_run56 : Option (Grid 11) := box17503_13_gram778_run56Rows.map Grid.ofRows
private theorem box17503_13_gram778_run56_eq : (box17503_13_gram778_run48.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3)) = box17503_13_gram778_run56 := by decide +kernel

private def box17503_13_gram778_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram778_run56.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a140818671))).map Grid.toRows)
private def box17503_13_gram778_run64 : Option (Grid 11) := box17503_13_gram778_run64Rows.map Grid.ofRows
private theorem box17503_13_gram778_run64_eq : (box17503_13_gram778_run56.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a140818671)) = box17503_13_gram778_run64 := by decide +kernel

private def box17503_13_gram778_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram778_run64.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281))).map Grid.toRows)
private def box17503_13_gram778_run72 : Option (Grid 11) := box17503_13_gram778_run72Rows.map Grid.ofRows
private theorem box17503_13_gram778_run72_eq : (box17503_13_gram778_run64.bind (run row17503Orientation.signs 8 0xa2404296a2856482a042408142808240429682a5a2859281)) = box17503_13_gram778_run72 := by decide +kernel

private def box17503_13_gram778_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram778_run72.bind (run row17503Orientation.signs 4 0xa2404296a2856482))).map Grid.toRows)
private def box17503_13_gram778_run80 : Option (Grid 11) := box17503_13_gram778_run80Rows.map Grid.ofRows
private theorem box17503_13_gram778_run80_eq : (box17503_13_gram778_run72.bind (run row17503Orientation.signs 4 0xa2404296a2856482)) = box17503_13_gram778_run80 := by decide +kernel

private theorem box17503_13_gram778_run : box17503_13_gram772_right.bind (run row17503Orientation.signs 84 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a38591a470a461948073408184a0a98053a891a870a487a3a071a341a04140314310) = box17503_13_gram778_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a38591a470a461948073408184a0a98053a891a870a487a3a071a341a04140314310 box17503_13_gram778_run0_eq (run_from_eq row17503Orientation.signs 8 68 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a38591a470a461948073408184a0a98053a8 box17503_13_gram778_run8_eq (run_from_eq row17503Orientation.signs 8 60 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a385 box17503_13_gram778_run16_eq (run_from_eq row17503Orientation.signs 8 52 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073 box17503_13_gram778_run24_eq (run_from_eq row17503Orientation.signs 8 44 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a9802180 box17503_13_gram778_run32_eq (run_from_eq row17503Orientation.signs 8 36 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a37483 box17503_13_gram778_run40_eq (run_from_eq row17503Orientation.signs 8 28 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a341 box17503_13_gram778_run48_eq (run_from_eq row17503Orientation.signs 8 20 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3 box17503_13_gram778_run56_eq (run_from_eq row17503Orientation.signs 8 12 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a140818671 box17503_13_gram778_run64_eq (run_from_eq row17503Orientation.signs 8 4 0xa2404296a2856482a042408142808240429682a5a2859281 box17503_13_gram778_run72_eq (box17503_13_gram778_run80_eq))))))))))

def box17503_13_gram778 : Tree 11 := .close 84 0xa2404296a2856482a042408142808240429682a5a2859281428184a064808240429642a1408186719271a07184a042a064802180619487a3807397817281708140818671a071a34184a06480431064a991a470a487a374838073708140818671a34184a0a98021806120431070a46194608487a374838073908140818671a34184a021804310a38591a470a461948073408184a0a98053a891a870a487a3a071a341a04140314310
private theorem box17503_13_gram778_checked : box17503_13_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram772_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram778_run (by decide +kernel)

def box17503_13_gram772 : Tree 11 := .split 11 0x91a44031a98043104381908170814081904187312180 1 10 (175480232555112) box17503_13_gram773 box17503_13_gram778
private theorem box17503_13_gram772_checked : box17503_13_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram771_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram772_run box17503_13_gram772_left_eq box17503_13_gram772_right_eq box17503_13_gram773_checked box17503_13_gram778_checked

private def box17503_13_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram771_right.bind (run row17503Orientation.signs 8 0x619464a9a9809081408191a4a9809081904191a887a18031))).map Grid.toRows)
private def box17503_13_gram779_run0 : Option (Grid 11) := box17503_13_gram779_run0Rows.map Grid.ofRows
private theorem box17503_13_gram779_run0_eq : (box17503_13_gram771_right.bind (run row17503Orientation.signs 8 0x619464a9a9809081408191a4a9809081904191a887a18031)) = box17503_13_gram779_run0 := by decide +kernel

private def box17503_13_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram779_run0.bind (run row17503Orientation.signs 4 0x619464a9a9809081))).map Grid.toRows)
private def box17503_13_gram779_run8 : Option (Grid 11) := box17503_13_gram779_run8Rows.map Grid.ofRows
private theorem box17503_13_gram779_run8_eq : (box17503_13_gram779_run0.bind (run row17503Orientation.signs 4 0x619464a9a9809081)) = box17503_13_gram779_run8 := by decide +kernel

private theorem box17503_13_gram779_run : box17503_13_gram771_right.bind (run row17503Orientation.signs 12 0x619464a9a9809081408191a4a9809081904191a887a18031) = box17503_13_gram779_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x619464a9a9809081408191a4a9809081904191a887a18031 box17503_13_gram779_run0_eq (box17503_13_gram779_run8_eq)

private def box17503_13_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram779_run8 0 0 1 10 (175480232555112) false).map Grid.toRows)
private def box17503_13_gram779_left : Option (Grid 11) := box17503_13_gram779_leftRows.map Grid.ofRows
private theorem box17503_13_gram779_left_eq : splitChild? row17503Orientation.signs box17503_13_gram779_run8 0 0 1 10 (175480232555112) false = box17503_13_gram779_left := by decide +kernel

private def box17503_13_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram779_run8 0 0 1 10 (175480232555112) true).map Grid.toRows)
private def box17503_13_gram779_right : Option (Grid 11) := box17503_13_gram779_rightRows.map Grid.ofRows
private theorem box17503_13_gram779_right_eq : splitChild? row17503Orientation.signs box17503_13_gram779_run8 0 0 1 10 (175480232555112) true = box17503_13_gram779_right := by decide +kernel

private theorem box17503_13_gram780_run : box17503_13_gram779_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram779_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram779_left

private def box17503_13_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram779_left 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram780_left : Option (Grid 11) := box17503_13_gram780_leftRows.map Grid.ofRows
private theorem box17503_13_gram780_left_eq : splitChild? row17503Orientation.signs box17503_13_gram779_left 0 0 8 10 (-175480232555113) false = box17503_13_gram780_left := by decide +kernel

private def box17503_13_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram779_left 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram780_right : Option (Grid 11) := box17503_13_gram780_rightRows.map Grid.ofRows
private theorem box17503_13_gram780_right_eq : splitChild? row17503Orientation.signs box17503_13_gram779_left 0 0 8 10 (-175480232555113) true = box17503_13_gram780_right := by decide +kernel

private def box17503_13_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram780_left.bind (run row17503Orientation.signs 8 0x86212180824061a9429682a5a2856194825492a1428142a0218084a964a981a991a8a098867387a1a980))).map Grid.toRows)
private def box17503_13_gram781_run0 : Option (Grid 11) := box17503_13_gram781_run0Rows.map Grid.ofRows
private theorem box17503_13_gram781_run0_eq : (box17503_13_gram780_left.bind (run row17503Orientation.signs 8 0x86212180824061a9429682a5a2856194825492a1428142a0218084a964a981a991a8a098867387a1a980)) = box17503_13_gram781_run0 := by decide +kernel

private def box17503_13_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram781_run0.bind (run row17503Orientation.signs 8 0x86212180824061a9429682a5a2856194825492a1428142a02180))).map Grid.toRows)
private def box17503_13_gram781_run8 : Option (Grid 11) := box17503_13_gram781_run8Rows.map Grid.ofRows
private theorem box17503_13_gram781_run8_eq : (box17503_13_gram781_run0.bind (run row17503Orientation.signs 8 0x86212180824061a9429682a5a2856194825492a1428142a02180)) = box17503_13_gram781_run8 := by decide +kernel

private def box17503_13_gram781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram781_run8.bind (run row17503Orientation.signs 5 0x86212180824061a94296))).map Grid.toRows)
private def box17503_13_gram781_run16 : Option (Grid 11) := box17503_13_gram781_run16Rows.map Grid.ofRows
private theorem box17503_13_gram781_run16_eq : (box17503_13_gram781_run8.bind (run row17503Orientation.signs 5 0x86212180824061a94296)) = box17503_13_gram781_run16 := by decide +kernel

private theorem box17503_13_gram781_run : box17503_13_gram780_left.bind (run row17503Orientation.signs 21 0x86212180824061a9429682a5a2856194825492a1428142a0218084a964a981a991a8a098867387a1a980) = box17503_13_gram781_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x86212180824061a9429682a5a2856194825492a1428142a0218084a964a981a991a8a098867387a1a980 box17503_13_gram781_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x86212180824061a9429682a5a2856194825492a1428142a02180 box17503_13_gram781_run8_eq (box17503_13_gram781_run16_eq))

def box17503_13_gram781 : Tree 11 := .close 21 0x86212180824061a9429682a5a2856194825492a1428142a0218084a964a981a991a8a098867387a1a980
private theorem box17503_13_gram781_checked : box17503_13_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram780_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram781_run (by decide +kernel)

private def box17503_13_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram780_right.bind (run row17503Orientation.signs 8 0x619484a964a9a980a09882a5a285908191a4a9809081a09891a4))).map Grid.toRows)
private def box17503_13_gram782_run0 : Option (Grid 11) := box17503_13_gram782_run0Rows.map Grid.ofRows
private theorem box17503_13_gram782_run0_eq : (box17503_13_gram780_right.bind (run row17503Orientation.signs 8 0x619484a964a9a980a09882a5a285908191a4a9809081a09891a4)) = box17503_13_gram782_run0 := by decide +kernel

private def box17503_13_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram782_run0.bind (run row17503Orientation.signs 5 0x619484a964a9a980a098))).map Grid.toRows)
private def box17503_13_gram782_run8 : Option (Grid 11) := box17503_13_gram782_run8Rows.map Grid.ofRows
private theorem box17503_13_gram782_run8_eq : (box17503_13_gram782_run0.bind (run row17503Orientation.signs 5 0x619484a964a9a980a098)) = box17503_13_gram782_run8 := by decide +kernel

private theorem box17503_13_gram782_run : box17503_13_gram780_right.bind (run row17503Orientation.signs 13 0x619484a964a9a980a09882a5a285908191a4a9809081a09891a4) = box17503_13_gram782_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x619484a964a9a980a09882a5a285908191a4a9809081a09891a4 box17503_13_gram782_run0_eq (box17503_13_gram782_run8_eq)

private def box17503_13_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram782_run8 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram782_left : Option (Grid 11) := box17503_13_gram782_leftRows.map Grid.ofRows
private theorem box17503_13_gram782_left_eq : splitChild? row17503Orientation.signs box17503_13_gram782_run8 0 0 1 8 (80014236450439) false = box17503_13_gram782_left := by decide +kernel

private def box17503_13_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram782_run8 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram782_right : Option (Grid 11) := box17503_13_gram782_rightRows.map Grid.ofRows
private theorem box17503_13_gram782_right_eq : splitChild? row17503Orientation.signs box17503_13_gram782_run8 0 0 1 8 (80014236450439) true = box17503_13_gram782_right := by decide +kernel

private def box17503_13_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram782_left.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a285619464204296608482549281408186718490428021806120421084a19081408180312180))).map Grid.toRows)
private def box17503_13_gram783_run0 : Option (Grid 11) := box17503_13_gram783_run0Rows.map Grid.ofRows
private theorem box17503_13_gram783_run0_eq : (box17503_13_gram782_left.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a285619464204296608482549281408186718490428021806120421084a19081408180312180)) = box17503_13_gram783_run0 := by decide +kernel

private def box17503_13_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram783_run0.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a2856194642042966084825492814081867184904280))).map Grid.toRows)
private def box17503_13_gram783_run8 : Option (Grid 11) := box17503_13_gram783_run8Rows.map Grid.ofRows
private theorem box17503_13_gram783_run8_eq : (box17503_13_gram783_run0.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a2856194642042966084825492814081867184904280)) = box17503_13_gram783_run8 := by decide +kernel

private def box17503_13_gram783_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram783_run8.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a28561946420))).map Grid.toRows)
private def box17503_13_gram783_run16 : Option (Grid 11) := box17503_13_gram783_run16Rows.map Grid.ofRows
private theorem box17503_13_gram783_run16_eq : (box17503_13_gram783_run8.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a28561946420)) = box17503_13_gram783_run16 := by decide +kernel

private def box17503_13_gram783_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram783_run16.bind (run row17503Orientation.signs 3 0x429664828671))).map Grid.toRows)
private def box17503_13_gram783_run24 : Option (Grid 11) := box17503_13_gram783_run24Rows.map Grid.ofRows
private theorem box17503_13_gram783_run24_eq : (box17503_13_gram783_run16.bind (run row17503Orientation.signs 3 0x429664828671)) = box17503_13_gram783_run24 := by decide +kernel

private theorem box17503_13_gram783_run : box17503_13_gram782_left.bind (run row17503Orientation.signs 27 0x429664828671428082406420429682a5a285619464204296608482549281408186718490428021806120421084a19081408180312180) = box17503_13_gram783_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429664828671428082406420429682a5a285619464204296608482549281408186718490428021806120421084a19081408180312180 box17503_13_gram783_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429664828671428082406420429682a5a2856194642042966084825492814081867184904280 box17503_13_gram783_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429664828671428082406420429682a5a28561946420 box17503_13_gram783_run16_eq (box17503_13_gram783_run24_eq)))

def box17503_13_gram783 : Tree 11 := .close 27 0x429664828671428082406420429682a5a285619464204296608482549281408186718490428021806120421084a19081408180312180
private theorem box17503_13_gram783_checked : box17503_13_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram782_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram783_run (by decide +kernel)

private def box17503_13_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram782_right.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a1428190814081867142a08490a980218061a991a850a8a09891a4718387a184a1a981a08190818031))).map Grid.toRows)
private def box17503_13_gram784_run0 : Option (Grid 11) := box17503_13_gram784_run0Rows.map Grid.ofRows
private theorem box17503_13_gram784_run0_eq : (box17503_13_gram782_right.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a1428190814081867142a08490a980218061a991a850a8a09891a4718387a184a1a981a08190818031)) = box17503_13_gram784_run0 := by decide +kernel

private def box17503_13_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram784_run0.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a1428190814081867142a08490a980218061a991a850a8a098))).map Grid.toRows)
private def box17503_13_gram784_run8 : Option (Grid 11) := box17503_13_gram784_run8Rows.map Grid.ofRows
private theorem box17503_13_gram784_run8_eq : (box17503_13_gram784_run0.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a1428190814081867142a08490a980218061a991a850a8a098)) = box17503_13_gram784_run8 := by decide +kernel

private def box17503_13_gram784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram784_run8.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a14281908140818671))).map Grid.toRows)
private def box17503_13_gram784_run16 : Option (Grid 11) := box17503_13_gram784_run16Rows.map Grid.ofRows
private theorem box17503_13_gram784_run16_eq : (box17503_13_gram784_run8.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a14281908140818671)) = box17503_13_gram784_run16 := by decide +kernel

private def box17503_13_gram784_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram784_run16.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a4))).map Grid.toRows)
private def box17503_13_gram784_run24 : Option (Grid 11) := box17503_13_gram784_run24Rows.map Grid.ofRows
private theorem box17503_13_gram784_run24_eq : (box17503_13_gram784_run16.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a4)) = box17503_13_gram784_run24 := by decide +kernel

private def box17503_13_gram784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram784_run24.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a2856194825460528490))).map Grid.toRows)
private def box17503_13_gram784_run32 : Option (Grid 11) := box17503_13_gram784_run32Rows.map Grid.ofRows
private theorem box17503_13_gram784_run32_eq : (box17503_13_gram784_run24.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a2856194825460528490)) = box17503_13_gram784_run32 := by decide +kernel

private def box17503_13_gram784_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram784_run32.bind (run row17503Orientation.signs 4 0x8621218082408420))).map Grid.toRows)
private def box17503_13_gram784_run40 : Option (Grid 11) := box17503_13_gram784_run40Rows.map Grid.ofRows
private theorem box17503_13_gram784_run40_eq : (box17503_13_gram784_run32.bind (run row17503Orientation.signs 4 0x8621218082408420)) = box17503_13_gram784_run40 := by decide +kernel

private theorem box17503_13_gram784_run : box17503_13_gram782_right.bind (run row17503Orientation.signs 44 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a1428190814081867142a08490a980218061a991a850a8a09891a4718387a184a1a981a08190818031) = box17503_13_gram784_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a1428190814081867142a08490a980218061a991a850a8a09891a4718387a184a1a981a08190818031 box17503_13_gram784_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a1428190814081867142a08490a980218061a991a850a8a098 box17503_13_gram784_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a14281908140818671 box17503_13_gram784_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a4 box17503_13_gram784_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x86212180824084206120429682a5a2856194825460528490 box17503_13_gram784_run32_eq (box17503_13_gram784_run40_eq)))))

def box17503_13_gram784 : Tree 11 := .close 44 0x86212180824084206120429682a5a285619482546052849064804280218050a8a09882a5a28591a460848254605292a1428190814081867142a08490a980218061a991a850a8a09891a4718387a184a1a981a08190818031
private theorem box17503_13_gram784_checked : box17503_13_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram782_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram784_run (by decide +kernel)

def box17503_13_gram782 : Tree 11 := .split 13 0x619484a964a9a980a09882a5a285908191a4a9809081a09891a4 1 8 (80014236450439) box17503_13_gram783 box17503_13_gram784
private theorem box17503_13_gram782_checked : box17503_13_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram780_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram782_run box17503_13_gram782_left_eq box17503_13_gram782_right_eq box17503_13_gram783_checked box17503_13_gram784_checked

def box17503_13_gram780 : Tree 11 := .split 0 0x0 8 10 (-175480232555113) box17503_13_gram781 box17503_13_gram782
private theorem box17503_13_gram780_checked : box17503_13_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram779_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram780_run box17503_13_gram780_left_eq box17503_13_gram780_right_eq box17503_13_gram781_checked box17503_13_gram782_checked

private def box17503_13_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram779_right.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a461949781908140818671a941648061a991a882a5a28591a47183867387a184a1a841a041a031))).map Grid.toRows)
private def box17503_13_gram785_run0 : Option (Grid 11) := box17503_13_gram785_run0Rows.map Grid.ofRows
private theorem box17503_13_gram785_run0_eq : (box17503_13_gram779_right.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a461949781908140818671a941648061a991a882a5a28591a47183867387a184a1a841a041a031)) = box17503_13_gram785_run0 := by decide +kernel

private def box17503_13_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram785_run0.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a461949781908140818671a941648061a991a882a5a285))).map Grid.toRows)
private def box17503_13_gram785_run8 : Option (Grid 11) := box17503_13_gram785_run8Rows.map Grid.ofRows
private theorem box17503_13_gram785_run8_eq : (box17503_13_gram785_run0.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a461949781908140818671a941648061a991a882a5a285)) = box17503_13_gram785_run8 := by decide +kernel

private def box17503_13_gram785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram785_run8.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a4619497819081))).map Grid.toRows)
private def box17503_13_gram785_run16 : Option (Grid 11) := box17503_13_gram785_run16Rows.map Grid.ofRows
private theorem box17503_13_gram785_run16_eq : (box17503_13_gram785_run8.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a4619497819081)) = box17503_13_gram785_run16 := by decide +kernel

private def box17503_13_gram785_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram785_run16.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a084906480))).map Grid.toRows)
private def box17503_13_gram785_run24 : Option (Grid 11) := box17503_13_gram785_run24Rows.map Grid.ofRows
private theorem box17503_13_gram785_run24_eq : (box17503_13_gram785_run16.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a084906480)) = box17503_13_gram785_run24 := by decide +kernel

private def box17503_13_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram785_run24.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9429682a5a28591a46194608471834081))).map Grid.toRows)
private def box17503_13_gram785_run32 : Option (Grid 11) := box17503_13_gram785_run32Rows.map Grid.ofRows
private theorem box17503_13_gram785_run32_eq : (box17503_13_gram785_run24.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9429682a5a28591a46194608471834081)) = box17503_13_gram785_run32 := by decide +kernel

private def box17503_13_gram785_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram785_run32.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9))).map Grid.toRows)
private def box17503_13_gram785_run40 : Option (Grid 11) := box17503_13_gram785_run40Rows.map Grid.ofRows
private theorem box17503_13_gram785_run40_eq : (box17503_13_gram785_run32.bind (run row17503Orientation.signs 8 0x108380626081867180316180824084a981a9)) = box17503_13_gram785_run40 := by decide +kernel

private def box17503_13_gram785_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram785_run40.bind (run row17503Orientation.signs 1 0x1083))).map Grid.toRows)
private def box17503_13_gram785_run48 : Option (Grid 11) := box17503_13_gram785_run48Rows.map Grid.ofRows
private theorem box17503_13_gram785_run48_eq : (box17503_13_gram785_run40.bind (run row17503Orientation.signs 1 0x1083)) = box17503_13_gram785_run48 := by decide +kernel

private theorem box17503_13_gram785_run : box17503_13_gram779_right.bind (run row17503Orientation.signs 49 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a461949781908140818671a941648061a991a882a5a28591a47183867387a184a1a841a041a031) = box17503_13_gram785_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a461949781908140818671a941648061a991a882a5a28591a47183867387a184a1a841a041a031 box17503_13_gram785_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a461949781908140818671a941648061a991a882a5a285 box17503_13_gram785_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a4619497819081 box17503_13_gram785_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a084906480 box17503_13_gram785_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x108380626081867180316180824084a981a9429682a5a28591a46194608471834081 box17503_13_gram785_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x108380626081867180316180824084a981a9 box17503_13_gram785_run40_eq (box17503_13_gram785_run48_eq))))))

def box17503_13_gram785 : Tree 11 := .close 49 0x108380626081867180316180824084a981a9429682a5a28591a4619460847183408186719271a941a841803142a08490648084a981a961a9a28591a461949781908140818671a941648061a991a882a5a28591a47183867387a184a1a841a041a031
private theorem box17503_13_gram785_checked : box17503_13_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram779_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram785_run (by decide +kernel)

def box17503_13_gram779 : Tree 11 := .split 12 0x619464a9a9809081408191a4a9809081904191a887a18031 1 10 (175480232555112) box17503_13_gram780 box17503_13_gram785
private theorem box17503_13_gram779_checked : box17503_13_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram771_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram779_run box17503_13_gram779_left_eq box17503_13_gram779_right_eq box17503_13_gram780_checked box17503_13_gram785_checked

def box17503_13_gram771 : Tree 11 := .split 14 0x91a4a28582a5a385a28582a5a285408153a884a582a5a985a385a285 1 8 (55969914769670) box17503_13_gram772 box17503_13_gram779
theorem box17503_13_gram771_checked : box17503_13_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram770_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram771_run box17503_13_gram771_left_eq box17503_13_gram771_right_eq box17503_13_gram772_checked box17503_13_gram779_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
