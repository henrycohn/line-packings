module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram725_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_29_gram726_run0 : Option (Grid 12) := box30328_29_gram726_run0Rows.map Grid.ofRows
private theorem box30328_29_gram726_run0_eq : (box30328_29_gram725_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram726_run0 := by decide +kernel

private theorem box30328_29_gram726_run : box30328_29_gram725_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram726_run0 :=
  box30328_29_gram726_run0_eq

private def box30328_29_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram726_run0 0 0 0 7 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram726_left : Option (Grid 12) := box30328_29_gram726_leftRows.map Grid.ofRows
private theorem box30328_29_gram726_left_eq : splitChild? row30328Orientation.signs box30328_29_gram726_run0 0 0 0 7 (141828560338006) false = box30328_29_gram726_left := by decide +kernel

private def box30328_29_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram726_run0 0 0 0 7 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram726_right : Option (Grid 12) := box30328_29_gram726_rightRows.map Grid.ofRows
private theorem box30328_29_gram726_right_eq : splitChild? row30328Orientation.signs box30328_29_gram726_run0 0 0 0 7 (141828560338006) true = box30328_29_gram726_right := by decide +kernel

private def box30328_29_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram726_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_29_gram727_run0 : Option (Grid 12) := box30328_29_gram727_run0Rows.map Grid.ofRows
private theorem box30328_29_gram727_run0_eq : (box30328_29_gram726_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_29_gram727_run0 := by decide +kernel

private theorem box30328_29_gram727_run : box30328_29_gram726_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_29_gram727_run0 :=
  box30328_29_gram727_run0_eq

private def box30328_29_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram727_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram727_left : Option (Grid 12) := box30328_29_gram727_leftRows.map Grid.ofRows
private theorem box30328_29_gram727_left_eq : splitChild? row30328Orientation.signs box30328_29_gram727_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram727_left := by decide +kernel

private def box30328_29_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram727_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram727_right : Option (Grid 12) := box30328_29_gram727_rightRows.map Grid.ofRows
private theorem box30328_29_gram727_right_eq : splitChild? row30328Orientation.signs box30328_29_gram727_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram727_right := by decide +kernel

private def box30328_29_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram727_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram728_run0 : Option (Grid 12) := box30328_29_gram728_run0Rows.map Grid.ofRows
private theorem box30328_29_gram728_run0_eq : (box30328_29_gram727_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_29_gram728_run0 := by decide +kernel

private theorem box30328_29_gram728_run : box30328_29_gram727_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_29_gram728_run0 :=
  box30328_29_gram728_run0_eq

private def box30328_29_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram728_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram728_left : Option (Grid 12) := box30328_29_gram728_leftRows.map Grid.ofRows
private theorem box30328_29_gram728_left_eq : splitChild? row30328Orientation.signs box30328_29_gram728_run0 0 0 0 5 (130578416770589) false = box30328_29_gram728_left := by decide +kernel

private def box30328_29_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram728_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram728_right : Option (Grid 12) := box30328_29_gram728_rightRows.map Grid.ofRows
private theorem box30328_29_gram728_right_eq : splitChild? row30328Orientation.signs box30328_29_gram728_run0 0 0 0 5 (130578416770589) true = box30328_29_gram728_right := by decide +kernel

private def box30328_29_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram728_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_29_gram729_run0 : Option (Grid 12) := box30328_29_gram729_run0Rows.map Grid.ofRows
private theorem box30328_29_gram729_run0_eq : (box30328_29_gram728_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_29_gram729_run0 := by decide +kernel

private theorem box30328_29_gram729_run : box30328_29_gram728_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_29_gram729_run0 :=
  box30328_29_gram729_run0_eq

private def box30328_29_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram729_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram729_left : Option (Grid 12) := box30328_29_gram729_leftRows.map Grid.ofRows
private theorem box30328_29_gram729_left_eq : splitChild? row30328Orientation.signs box30328_29_gram729_run0 0 0 0 7 (130578416770589) false = box30328_29_gram729_left := by decide +kernel

private def box30328_29_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram729_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram729_right : Option (Grid 12) := box30328_29_gram729_rightRows.map Grid.ofRows
private theorem box30328_29_gram729_right_eq : splitChild? row30328Orientation.signs box30328_29_gram729_run0 0 0 0 7 (130578416770589) true = box30328_29_gram729_right := by decide +kernel

private def box30328_29_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram729_left.bind (run row30328Orientation.signs 32 0x5386857653767685638586758765658387638732637032707260873076206520531082b6607363b880b68653317282305310321063b886508073875365723172607265b072a05310321053b7b073b3a0b073a3723172a0726072b052b3a072a06370b2103210b073a37231726072b3a03210b073a3723172a072b052b271b3a072a032a071a5a372a172a072b052b27172a032703120b3a771a5a372a172a07272a07120))).map Grid.toRows)
private def box30328_29_gram730_run0 : Option (Grid 12) := box30328_29_gram730_run0Rows.map Grid.ofRows
private theorem box30328_29_gram730_run0_eq : (box30328_29_gram729_left.bind (run row30328Orientation.signs 32 0x5386857653767685638586758765658387638732637032707260873076206520531082b6607363b880b68653317282305310321063b886508073875365723172607265b072a05310321053b7b073b3a0b073a3723172a0726072b052b3a072a06370b2103210b073a37231726072b3a03210b073a3723172a072b052b271b3a072a032a071a5a372a172a072b052b27172a032703120b3a771a5a372a172a07272a07120)) = box30328_29_gram730_run0 := by decide +kernel

private def box30328_29_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram730_run0.bind (run row30328Orientation.signs 32 0x5386857653767685638586758765658387638732637032707260873076206520531082b6607363b880b68653317282305310321063b886508073875365723172607265b072a05310321053b7b073b3a0b073a3723172a0726072b052b3a072a06370b210))).map Grid.toRows)
private def box30328_29_gram730_run32 : Option (Grid 12) := box30328_29_gram730_run32Rows.map Grid.ofRows
private theorem box30328_29_gram730_run32_eq : (box30328_29_gram730_run0.bind (run row30328Orientation.signs 32 0x5386857653767685638586758765658387638732637032707260873076206520531082b6607363b880b68653317282305310321063b886508073875365723172607265b072a05310321053b7b073b3a0b073a3723172a0726072b052b3a072a06370b210)) = box30328_29_gram730_run32 := by decide +kernel

private def box30328_29_gram730_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram730_run32.bind (run row30328Orientation.signs 18 0x5386857653767685638586758765658387638732637032707260873076206520531082b6))).map Grid.toRows)
private def box30328_29_gram730_run64 : Option (Grid 12) := box30328_29_gram730_run64Rows.map Grid.ofRows
private theorem box30328_29_gram730_run64_eq : (box30328_29_gram730_run32.bind (run row30328Orientation.signs 18 0x5386857653767685638586758765658387638732637032707260873076206520531082b6)) = box30328_29_gram730_run64 := by decide +kernel

private theorem box30328_29_gram730_run : box30328_29_gram729_left.bind (run row30328Orientation.signs 82 0x5386857653767685638586758765658387638732637032707260873076206520531082b6607363b880b68653317282305310321063b886508073875365723172607265b072a05310321053b7b073b3a0b073a3723172a0726072b052b3a072a06370b2103210b073a37231726072b3a03210b073a3723172a072b052b271b3a072a032a071a5a372a172a072b052b27172a032703120b3a771a5a372a172a07272a07120) = box30328_29_gram730_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x5386857653767685638586758765658387638732637032707260873076206520531082b6607363b880b68653317282305310321063b886508073875365723172607265b072a05310321053b7b073b3a0b073a3723172a0726072b052b3a072a06370b2103210b073a37231726072b3a03210b073a3723172a072b052b271b3a072a032a071a5a372a172a072b052b27172a032703120b3a771a5a372a172a07272a07120 box30328_29_gram730_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x5386857653767685638586758765658387638732637032707260873076206520531082b6607363b880b68653317282305310321063b886508073875365723172607265b072a05310321053b7b073b3a0b073a3723172a0726072b052b3a072a06370b210 box30328_29_gram730_run32_eq (box30328_29_gram730_run64_eq))

def box30328_29_gram730 : Tree 12 := .close 82 0x5386857653767685638586758765658387638732637032707260873076206520531082b6607363b880b68653317282305310321063b886508073875365723172607265b072a05310321053b7b073b3a0b073a3723172a0726072b052b3a072a06370b2103210b073a37231726072b3a03210b073a3723172a072b052b271b3a072a032a071a5a372a172a072b052b27172a032703120b3a771a5a372a172a07272a07120
private theorem box30328_29_gram730_checked : box30328_29_gram730.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram729_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram730_run (by decide +kernel)

private def box30328_29_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram729_right.bind (run row30328Orientation.signs 32 0x865353826372763285326532321063b882b686538253637265b0b250315082305320b210321063b853b7b0733172b3a072a032a0865071a5a372a172a072b052605272a0a12071203120b210b2a7b0a5a07380736572a072327072507230))).map Grid.toRows)
private def box30328_29_gram731_run0 : Option (Grid 12) := box30328_29_gram731_run0Rows.map Grid.ofRows
private theorem box30328_29_gram731_run0_eq : (box30328_29_gram729_right.bind (run row30328Orientation.signs 32 0x865353826372763285326532321063b882b686538253637265b0b250315082305320b210321063b853b7b0733172b3a072a032a0865071a5a372a172a072b052605272a0a12071203120b210b2a7b0a5a07380736572a072327072507230)) = box30328_29_gram731_run0 := by decide +kernel

private def box30328_29_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram731_run0.bind (run row30328Orientation.signs 15 0x865353826372763285326532321063b882b686538253637265b0b2503150))).map Grid.toRows)
private def box30328_29_gram731_run32 : Option (Grid 12) := box30328_29_gram731_run32Rows.map Grid.ofRows
private theorem box30328_29_gram731_run32_eq : (box30328_29_gram731_run0.bind (run row30328Orientation.signs 15 0x865353826372763285326532321063b882b686538253637265b0b2503150)) = box30328_29_gram731_run32 := by decide +kernel

private theorem box30328_29_gram731_run : box30328_29_gram729_right.bind (run row30328Orientation.signs 47 0x865353826372763285326532321063b882b686538253637265b0b250315082305320b210321063b853b7b0733172b3a072a032a0865071a5a372a172a072b052605272a0a12071203120b210b2a7b0a5a07380736572a072327072507230) = box30328_29_gram731_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x865353826372763285326532321063b882b686538253637265b0b250315082305320b210321063b853b7b0733172b3a072a032a0865071a5a372a172a072b052605272a0a12071203120b210b2a7b0a5a07380736572a072327072507230 box30328_29_gram731_run0_eq (box30328_29_gram731_run32_eq)

def box30328_29_gram731 : Tree 12 := .close 47 0x865353826372763285326532321063b882b686538253637265b0b250315082305320b210321063b853b7b0733172b3a072a032a0865071a5a372a172a072b052605272a0a12071203120b210b2a7b0a5a07380736572a072327072507230
private theorem box30328_29_gram731_checked : box30328_29_gram731.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram729_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram731_run (by decide +kernel)

def box30328_29_gram729 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (130578416770589) box30328_29_gram730 box30328_29_gram731
private theorem box30328_29_gram729_checked : box30328_29_gram729.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram728_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram729_run box30328_29_gram729_left_eq box30328_29_gram729_right_eq box30328_29_gram730_checked box30328_29_gram731_checked

private def box30328_29_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram728_right.bind (run row30328Orientation.signs 3 0x6152b0522150))).map Grid.toRows)
private def box30328_29_gram732_run0 : Option (Grid 12) := box30328_29_gram732_run0Rows.map Grid.ofRows
private theorem box30328_29_gram732_run0_eq : (box30328_29_gram728_right.bind (run row30328Orientation.signs 3 0x6152b0522150)) = box30328_29_gram732_run0 := by decide +kernel

private theorem box30328_29_gram732_run : box30328_29_gram728_right.bind (run row30328Orientation.signs 3 0x6152b0522150) = box30328_29_gram732_run0 :=
  box30328_29_gram732_run0_eq

private def box30328_29_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram732_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram732_left : Option (Grid 12) := box30328_29_gram732_leftRows.map Grid.ofRows
private theorem box30328_29_gram732_left_eq : splitChild? row30328Orientation.signs box30328_29_gram732_run0 0 0 0 7 (130578416770589) false = box30328_29_gram732_left := by decide +kernel

private def box30328_29_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram732_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram732_right : Option (Grid 12) := box30328_29_gram732_rightRows.map Grid.ofRows
private theorem box30328_29_gram732_right_eq : splitChild? row30328Orientation.signs box30328_29_gram732_run0 0 0 0 7 (130578416770589) true = box30328_29_gram732_right := by decide +kernel

private def box30328_29_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram732_left.bind (run row30328Orientation.signs 32 0xb07380738753b052b3a0b2a0531053b7b0733172b052b3a0b2a071a5b073a372a172a072b052b3a0b2a072a032a0637071a5b073a072b0526052b3a0b2a072a0b0736572a372a172a072b052b3a0b2a072a032a0b073b052b3a0b2a0b073a072b3a072a0a372a07272a032a0a372a07272a0a0723270725071203120))).map Grid.toRows)
private def box30328_29_gram733_run0 : Option (Grid 12) := box30328_29_gram733_run0Rows.map Grid.ofRows
private theorem box30328_29_gram733_run0_eq : (box30328_29_gram732_left.bind (run row30328Orientation.signs 32 0xb07380738753b052b3a0b2a0531053b7b0733172b052b3a0b2a071a5b073a372a172a072b052b3a0b2a072a032a0637071a5b073a072b0526052b3a0b2a072a0b0736572a372a172a072b052b3a0b2a072a032a0b073b052b3a0b2a0b073a072b3a072a0a372a07272a032a0a372a07272a0a0723270725071203120)) = box30328_29_gram733_run0 := by decide +kernel

private def box30328_29_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram733_run0.bind (run row30328Orientation.signs 30 0xb07380738753b052b3a0b2a0531053b7b0733172b052b3a0b2a071a5b073a372a172a072b052b3a0b2a072a032a0637071a5b073a072b0526052b3a0))).map Grid.toRows)
private def box30328_29_gram733_run32 : Option (Grid 12) := box30328_29_gram733_run32Rows.map Grid.ofRows
private theorem box30328_29_gram733_run32_eq : (box30328_29_gram733_run0.bind (run row30328Orientation.signs 30 0xb07380738753b052b3a0b2a0531053b7b0733172b052b3a0b2a071a5b073a372a172a072b052b3a0b2a072a032a0637071a5b073a072b0526052b3a0)) = box30328_29_gram733_run32 := by decide +kernel

private theorem box30328_29_gram733_run : box30328_29_gram732_left.bind (run row30328Orientation.signs 62 0xb07380738753b052b3a0b2a0531053b7b0733172b052b3a0b2a071a5b073a372a172a072b052b3a0b2a072a032a0637071a5b073a072b0526052b3a0b2a072a0b0736572a372a172a072b052b3a0b2a072a032a0b073b052b3a0b2a0b073a072b3a072a0a372a07272a032a0a372a07272a0a0723270725071203120) = box30328_29_gram733_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0xb07380738753b052b3a0b2a0531053b7b0733172b052b3a0b2a071a5b073a372a172a072b052b3a0b2a072a032a0637071a5b073a072b0526052b3a0b2a072a0b0736572a372a172a072b052b3a0b2a072a032a0b073b052b3a0b2a0b073a072b3a072a0a372a07272a032a0a372a07272a0a0723270725071203120 box30328_29_gram733_run0_eq (box30328_29_gram733_run32_eq)

private def box30328_29_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram733_run32 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram733_left : Option (Grid 12) := box30328_29_gram733_leftRows.map Grid.ofRows
private theorem box30328_29_gram733_left_eq : splitChild? row30328Orientation.signs box30328_29_gram733_run32 0 0 5 7 (-159402334219390) false = box30328_29_gram733_left := by decide +kernel

private def box30328_29_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram733_run32 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram733_right : Option (Grid 12) := box30328_29_gram733_rightRows.map Grid.ofRows
private theorem box30328_29_gram733_right_eq : splitChild? row30328Orientation.signs box30328_29_gram733_run32 0 0 5 7 (-159402334219390) true = box30328_29_gram733_right := by decide +kernel

private def box30328_29_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram733_left.bind (run row30328Orientation.signs 32 0x763063b86073605286b08670873063b880b6658380738753865365b086a065a0637063b853b7a0b580738753b0526052a8b086a0b3a0b2a0a8b753b7b0a5ba758073a8538753a6726572))).map Grid.toRows)
private def box30328_29_gram734_run0 : Option (Grid 12) := box30328_29_gram734_run0Rows.map Grid.ofRows
private theorem box30328_29_gram734_run0_eq : (box30328_29_gram733_left.bind (run row30328Orientation.signs 32 0x763063b86073605286b08670873063b880b6658380738753865365b086a065a0637063b853b7a0b580738753b0526052a8b086a0b3a0b2a0a8b753b7b0a5ba758073a8538753a6726572)) = box30328_29_gram734_run0 := by decide +kernel

private def box30328_29_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram734_run0.bind (run row30328Orientation.signs 5 0x763063b86073605286b0))).map Grid.toRows)
private def box30328_29_gram734_run32 : Option (Grid 12) := box30328_29_gram734_run32Rows.map Grid.ofRows
private theorem box30328_29_gram734_run32_eq : (box30328_29_gram734_run0.bind (run row30328Orientation.signs 5 0x763063b86073605286b0)) = box30328_29_gram734_run32 := by decide +kernel

private theorem box30328_29_gram734_run : box30328_29_gram733_left.bind (run row30328Orientation.signs 37 0x763063b86073605286b08670873063b880b6658380738753865365b086a065a0637063b853b7a0b580738753b0526052a8b086a0b3a0b2a0a8b753b7b0a5ba758073a8538753a6726572) = box30328_29_gram734_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x763063b86073605286b08670873063b880b6658380738753865365b086a065a0637063b853b7a0b580738753b0526052a8b086a0b3a0b2a0a8b753b7b0a5ba758073a8538753a6726572 box30328_29_gram734_run0_eq (box30328_29_gram734_run32_eq)

def box30328_29_gram734 : Tree 12 := .close 37 0x763063b86073605286b08670873063b880b6658380738753865365b086a065a0637063b853b7a0b580738753b0526052a8b086a0b3a0b2a0a8b753b7b0a5ba758073a8538753a6726572
private theorem box30328_29_gram734_checked : box30328_29_gram734.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram733_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram734_run (by decide +kernel)

private def box30328_29_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram733_right.bind (run row30328Orientation.signs 32 0x706363726052763272a0321063b8a2b565838653a07265b072a0b370317086505310b21063b853b7a2b58673b073807387533172b052b3a072a032a0b21063b8a3b753b765a7b3a7b2a7a2b5b1a571a5ba75a175b073b052b3a0b2a08650))).map Grid.toRows)
private def box30328_29_gram735_run0 : Option (Grid 12) := box30328_29_gram735_run0Rows.map Grid.ofRows
private theorem box30328_29_gram735_run0_eq : (box30328_29_gram733_right.bind (run row30328Orientation.signs 32 0x706363726052763272a0321063b8a2b565838653a07265b072a0b370317086505310b21063b853b7a2b58673b073807387533172b052b3a072a032a0b21063b8a3b753b765a7b3a7b2a7a2b5b1a571a5ba75a175b073b052b3a0b2a08650)) = box30328_29_gram735_run0 := by decide +kernel

private def box30328_29_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram735_run0.bind (run row30328Orientation.signs 15 0x706363726052763272a0321063b8a2b565838653a07265b072a0b3703170))).map Grid.toRows)
private def box30328_29_gram735_run32 : Option (Grid 12) := box30328_29_gram735_run32Rows.map Grid.ofRows
private theorem box30328_29_gram735_run32_eq : (box30328_29_gram735_run0.bind (run row30328Orientation.signs 15 0x706363726052763272a0321063b8a2b565838653a07265b072a0b3703170)) = box30328_29_gram735_run32 := by decide +kernel

private theorem box30328_29_gram735_run : box30328_29_gram733_right.bind (run row30328Orientation.signs 47 0x706363726052763272a0321063b8a2b565838653a07265b072a0b370317086505310b21063b853b7a2b58673b073807387533172b052b3a072a032a0b21063b8a3b753b765a7b3a7b2a7a2b5b1a571a5ba75a175b073b052b3a0b2a08650) = box30328_29_gram735_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x706363726052763272a0321063b8a2b565838653a07265b072a0b370317086505310b21063b853b7a2b58673b073807387533172b052b3a072a032a0b21063b8a3b753b765a7b3a7b2a7a2b5b1a571a5ba75a175b073b052b3a0b2a08650 box30328_29_gram735_run0_eq (box30328_29_gram735_run32_eq)

def box30328_29_gram735 : Tree 12 := .close 47 0x706363726052763272a0321063b8a2b565838653a07265b072a0b370317086505310b21063b853b7a2b58673b073807387533172b052b3a072a032a0b21063b8a3b753b765a7b3a7b2a7a2b5b1a571a5ba75a175b073b052b3a0b2a08650
private theorem box30328_29_gram735_checked : box30328_29_gram735.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram733_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram735_run (by decide +kernel)

def box30328_29_gram733 : Tree 12 := .split 62 0xb07380738753b052b3a0b2a0531053b7b0733172b052b3a0b2a071a5b073a372a172a072b052b3a0b2a072a032a0637071a5b073a072b0526052b3a0b2a072a0b0736572a372a172a072b052b3a0b2a072a032a0b073b052b3a0b2a0b073a072b3a072a0a372a07272a032a0a372a07272a0a0723270725071203120 5 7 (-159402334219390) box30328_29_gram734 box30328_29_gram735
private theorem box30328_29_gram733_checked : box30328_29_gram733.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram732_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram733_run box30328_29_gram733_left_eq box30328_29_gram733_right_eq box30328_29_gram734_checked box30328_29_gram735_checked

private def box30328_29_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram732_right.bind (run row30328Orientation.signs 32 0x821080b68276817671a58194807360739872a17291726172873287b086b072a08670825087307130321063b882b680b697a692a671a58073a672a1723172a072b052605287b0b3a0b2a072a032a08650823071a580736572a372a172a072b052605287b065a0b2a072a032a06370a1207120b2a7b0a5a07380736572a372a07260723270725072303120))).map Grid.toRows)
private def box30328_29_gram736_run0 : Option (Grid 12) := box30328_29_gram736_run0Rows.map Grid.ofRows
private theorem box30328_29_gram736_run0_eq : (box30328_29_gram732_right.bind (run row30328Orientation.signs 32 0x821080b68276817671a58194807360739872a17291726172873287b086b072a08670825087307130321063b882b680b697a692a671a58073a672a1723172a072b052605287b0b3a0b2a072a032a08650823071a580736572a372a172a072b052605287b065a0b2a072a032a06370a1207120b2a7b0a5a07380736572a372a07260723270725072303120)) = box30328_29_gram736_run0 := by decide +kernel

private def box30328_29_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram736_run0.bind (run row30328Orientation.signs 32 0x821080b68276817671a58194807360739872a17291726172873287b086b072a08670825087307130321063b882b680b697a692a671a58073a672a1723172a072b052605287b0b3a0b2a0))).map Grid.toRows)
private def box30328_29_gram736_run32 : Option (Grid 12) := box30328_29_gram736_run32Rows.map Grid.ofRows
private theorem box30328_29_gram736_run32_eq : (box30328_29_gram736_run0.bind (run row30328Orientation.signs 32 0x821080b68276817671a58194807360739872a17291726172873287b086b072a08670825087307130321063b882b680b697a692a671a58073a672a1723172a072b052605287b0b3a0b2a0)) = box30328_29_gram736_run32 := by decide +kernel

private def box30328_29_gram736_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram736_run32.bind (run row30328Orientation.signs 5 0x821080b68276817671a5))).map Grid.toRows)
private def box30328_29_gram736_run64 : Option (Grid 12) := box30328_29_gram736_run64Rows.map Grid.ofRows
private theorem box30328_29_gram736_run64_eq : (box30328_29_gram736_run32.bind (run row30328Orientation.signs 5 0x821080b68276817671a5)) = box30328_29_gram736_run64 := by decide +kernel

private theorem box30328_29_gram736_run : box30328_29_gram732_right.bind (run row30328Orientation.signs 69 0x821080b68276817671a58194807360739872a17291726172873287b086b072a08670825087307130321063b882b680b697a692a671a58073a672a1723172a072b052605287b0b3a0b2a072a032a08650823071a580736572a372a172a072b052605287b065a0b2a072a032a06370a1207120b2a7b0a5a07380736572a372a07260723270725072303120) = box30328_29_gram736_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x821080b68276817671a58194807360739872a17291726172873287b086b072a08670825087307130321063b882b680b697a692a671a58073a672a1723172a072b052605287b0b3a0b2a072a032a08650823071a580736572a372a172a072b052605287b065a0b2a072a032a06370a1207120b2a7b0a5a07380736572a372a07260723270725072303120 box30328_29_gram736_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x821080b68276817671a58194807360739872a17291726172873287b086b072a08670825087307130321063b882b680b697a692a671a58073a672a1723172a072b052605287b0b3a0b2a0 box30328_29_gram736_run32_eq (box30328_29_gram736_run64_eq))

def box30328_29_gram736 : Tree 12 := .close 69 0x821080b68276817671a58194807360739872a17291726172873287b086b072a08670825087307130321063b882b680b697a692a671a58073a672a1723172a072b052605287b0b3a0b2a072a032a08650823071a580736572a372a172a072b052605287b065a0b2a072a032a06370a1207120b2a7b0a5a07380736572a372a07260723270725072303120
private theorem box30328_29_gram736_checked : box30328_29_gram736.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram732_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram736_run (by decide +kernel)

def box30328_29_gram732 : Tree 12 := .split 3 0x6152b0522150 0 7 (130578416770589) box30328_29_gram733 box30328_29_gram736
private theorem box30328_29_gram732_checked : box30328_29_gram732.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram728_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram732_run box30328_29_gram732_left_eq box30328_29_gram732_right_eq box30328_29_gram733_checked box30328_29_gram736_checked

def box30328_29_gram728 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (130578416770589) box30328_29_gram729 box30328_29_gram732
private theorem box30328_29_gram728_checked : box30328_29_gram728.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram727_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram728_run box30328_29_gram728_left_eq box30328_29_gram728_right_eq box30328_29_gram729_checked box30328_29_gram732_checked

private def box30328_29_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram727_right.bind (run row30328Orientation.signs 5 0x807365a7b2a687b5ba75))).map Grid.toRows)
private def box30328_29_gram737_run0 : Option (Grid 12) := box30328_29_gram737_run0Rows.map Grid.ofRows
private theorem box30328_29_gram737_run0_eq : (box30328_29_gram727_right.bind (run row30328Orientation.signs 5 0x807365a7b2a687b5ba75)) = box30328_29_gram737_run0 := by decide +kernel

private theorem box30328_29_gram737_run : box30328_29_gram727_right.bind (run row30328Orientation.signs 5 0x807365a7b2a687b5ba75) = box30328_29_gram737_run0 :=
  box30328_29_gram737_run0_eq

private def box30328_29_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram737_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram737_left : Option (Grid 12) := box30328_29_gram737_leftRows.map Grid.ofRows
private theorem box30328_29_gram737_left_eq : splitChild? row30328Orientation.signs box30328_29_gram737_run0 0 0 0 5 (130578416770589) false = box30328_29_gram737_left := by decide +kernel

private def box30328_29_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram737_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram737_right : Option (Grid 12) := box30328_29_gram737_rightRows.map Grid.ofRows
private theorem box30328_29_gram737_right_eq : splitChild? row30328Orientation.signs box30328_29_gram737_run0 0 0 0 5 (130578416770589) true = box30328_29_gram737_right := by decide +kernel

private def box30328_29_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram737_left.bind (run row30328Orientation.signs 7 0x71a5a1b771203120a0b5b0522150))).map Grid.toRows)
private def box30328_29_gram738_run0 : Option (Grid 12) := box30328_29_gram738_run0Rows.map Grid.ofRows
private theorem box30328_29_gram738_run0_eq : (box30328_29_gram737_left.bind (run row30328Orientation.signs 7 0x71a5a1b771203120a0b5b0522150)) = box30328_29_gram738_run0 := by decide +kernel

private theorem box30328_29_gram738_run : box30328_29_gram737_left.bind (run row30328Orientation.signs 7 0x71a5a1b771203120a0b5b0522150) = box30328_29_gram738_run0 :=
  box30328_29_gram738_run0_eq

private def box30328_29_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram738_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram738_left : Option (Grid 12) := box30328_29_gram738_leftRows.map Grid.ofRows
private theorem box30328_29_gram738_left_eq : splitChild? row30328Orientation.signs box30328_29_gram738_run0 0 0 0 7 (130578416770589) false = box30328_29_gram738_left := by decide +kernel

private def box30328_29_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram738_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram738_right : Option (Grid 12) := box30328_29_gram738_rightRows.map Grid.ofRows
private theorem box30328_29_gram738_right_eq : splitChild? row30328Orientation.signs box30328_29_gram738_run0 0 0 0 7 (130578416770589) true = box30328_29_gram738_right := by decide +kernel

private def box30328_29_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram738_left.bind (run row30328Orientation.signs 32 0x65838563865363726532725172a05370715071305320321063b853b7b3a5a372317086505310321053a7a2b53172a07260723270b2107210b3a7b0a7b1a571a5a1756572a372a17272a07120))).map Grid.toRows)
private def box30328_29_gram739_run0 : Option (Grid 12) := box30328_29_gram739_run0Rows.map Grid.ofRows
private theorem box30328_29_gram739_run0_eq : (box30328_29_gram738_left.bind (run row30328Orientation.signs 32 0x65838563865363726532725172a05370715071305320321063b853b7b3a5a372317086505310321053a7a2b53172a07260723270b2107210b3a7b0a7b1a571a5a1756572a372a17272a07120)) = box30328_29_gram739_run0 := by decide +kernel

private def box30328_29_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram739_run0.bind (run row30328Orientation.signs 6 0x658385638653637265327251))).map Grid.toRows)
private def box30328_29_gram739_run32 : Option (Grid 12) := box30328_29_gram739_run32Rows.map Grid.ofRows
private theorem box30328_29_gram739_run32_eq : (box30328_29_gram739_run0.bind (run row30328Orientation.signs 6 0x658385638653637265327251)) = box30328_29_gram739_run32 := by decide +kernel

private theorem box30328_29_gram739_run : box30328_29_gram738_left.bind (run row30328Orientation.signs 38 0x65838563865363726532725172a05370715071305320321063b853b7b3a5a372317086505310321053a7a2b53172a07260723270b2107210b3a7b0a7b1a571a5a1756572a372a17272a07120) = box30328_29_gram739_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x65838563865363726532725172a05370715071305320321063b853b7b3a5a372317086505310321053a7a2b53172a07260723270b2107210b3a7b0a7b1a571a5a1756572a372a17272a07120 box30328_29_gram739_run0_eq (box30328_29_gram739_run32_eq)

def box30328_29_gram739 : Tree 12 := .close 38 0x65838563865363726532725172a05370715071305320321063b853b7b3a5a372317086505310321053a7a2b53172a07260723270b2107210b3a7b0a7b1a571a5a1756572a372a17272a07120
private theorem box30328_29_gram739_checked : box30328_29_gram739.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram738_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram739_run (by decide +kernel)

private def box30328_29_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram738_right.bind (run row30328Orientation.signs 32 0x7632321063b8b3a5865331708650531063b853b731b7b3a5b1a571a5a1756572a372a172607272a0637086505320a1207120b3a753a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_29_gram740_run0 : Option (Grid 12) := box30328_29_gram740_run0Rows.map Grid.ofRows
private theorem box30328_29_gram740_run0_eq : (box30328_29_gram738_right.bind (run row30328Orientation.signs 32 0x7632321063b8b3a5865331708650531063b853b731b7b3a5b1a571a5a1756572a372a172607272a0637086505320a1207120b3a753a7a07380736572a372a072607232707230)) = box30328_29_gram740_run0 := by decide +kernel

private def box30328_29_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram740_run0.bind (run row30328Orientation.signs 3 0x7632321063b8))).map Grid.toRows)
private def box30328_29_gram740_run32 : Option (Grid 12) := box30328_29_gram740_run32Rows.map Grid.ofRows
private theorem box30328_29_gram740_run32_eq : (box30328_29_gram740_run0.bind (run row30328Orientation.signs 3 0x7632321063b8)) = box30328_29_gram740_run32 := by decide +kernel

private theorem box30328_29_gram740_run : box30328_29_gram738_right.bind (run row30328Orientation.signs 35 0x7632321063b8b3a5865331708650531063b853b731b7b3a5b1a571a5a1756572a372a172607272a0637086505320a1207120b3a753a7a07380736572a372a072607232707230) = box30328_29_gram740_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x7632321063b8b3a5865331708650531063b853b731b7b3a5b1a571a5a1756572a372a172607272a0637086505320a1207120b3a753a7a07380736572a372a072607232707230 box30328_29_gram740_run0_eq (box30328_29_gram740_run32_eq)

def box30328_29_gram740 : Tree 12 := .close 35 0x7632321063b8b3a5865331708650531063b853b731b7b3a5b1a571a5a1756572a372a172607272a0637086505320a1207120b3a753a7a07380736572a372a072607232707230
private theorem box30328_29_gram740_checked : box30328_29_gram740.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram738_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram740_run (by decide +kernel)

def box30328_29_gram738 : Tree 12 := .split 7 0x71a5a1b771203120a0b5b0522150 0 7 (130578416770589) box30328_29_gram739 box30328_29_gram740
private theorem box30328_29_gram738_checked : box30328_29_gram738.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram737_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram738_run box30328_29_gram738_left_eq box30328_29_gram738_right_eq box30328_29_gram739_checked box30328_29_gram740_checked

private def box30328_29_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram737_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_29_gram741_run0 : Option (Grid 12) := box30328_29_gram741_run0Rows.map Grid.ofRows
private theorem box30328_29_gram741_run0_eq : (box30328_29_gram737_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_29_gram741_run0 := by decide +kernel

private theorem box30328_29_gram741_run : box30328_29_gram737_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_29_gram741_run0 :=
  box30328_29_gram741_run0_eq

private def box30328_29_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram741_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram741_left : Option (Grid 12) := box30328_29_gram741_leftRows.map Grid.ofRows
private theorem box30328_29_gram741_left_eq : splitChild? row30328Orientation.signs box30328_29_gram741_run0 0 0 0 7 (130578416770589) false = box30328_29_gram741_left := by decide +kernel

private def box30328_29_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram741_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram741_right : Option (Grid 12) := box30328_29_gram741_rightRows.map Grid.ofRows
private theorem box30328_29_gram741_right_eq : splitChild? row30328Orientation.signs box30328_29_gram741_run0 0 0 0 7 (130578416770589) true = box30328_29_gram741_right := by decide +kernel

private def box30328_29_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram741_left.bind (run row30328Orientation.signs 32 0x806565838073637287626052653272a0865063b853b782b6b375658386738753a253825380536372a0728230b3105310321063b853b7b3a58673b07380738753a37272a032a063703170531063b853b7a2b5b3a58675b2756572a3723172a072607272a053103210a2b53172a07272a032a0b210b1a571a5a175a372a172a07272a032703120b3a7b0a771a5a172a07272a07120))).map Grid.toRows)
private def box30328_29_gram742_run0 : Option (Grid 12) := box30328_29_gram742_run0Rows.map Grid.ofRows
private theorem box30328_29_gram742_run0_eq : (box30328_29_gram741_left.bind (run row30328Orientation.signs 32 0x806565838073637287626052653272a0865063b853b782b6b375658386738753a253825380536372a0728230b3105310321063b853b7b3a58673b07380738753a37272a032a063703170531063b853b7a2b5b3a58675b2756572a3723172a072607272a053103210a2b53172a07272a032a0b210b1a571a5a175a372a172a07272a032703120b3a7b0a771a5a172a07272a07120)) = box30328_29_gram742_run0 := by decide +kernel

private def box30328_29_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram742_run0.bind (run row30328Orientation.signs 32 0x806565838073637287626052653272a0865063b853b782b6b375658386738753a253825380536372a0728230b3105310321063b853b7b3a58673b07380738753a37272a032a063703170531063b853b7a2b5b3a5))).map Grid.toRows)
private def box30328_29_gram742_run32 : Option (Grid 12) := box30328_29_gram742_run32Rows.map Grid.ofRows
private theorem box30328_29_gram742_run32_eq : (box30328_29_gram742_run0.bind (run row30328Orientation.signs 32 0x806565838073637287626052653272a0865063b853b782b6b375658386738753a253825380536372a0728230b3105310321063b853b7b3a58673b07380738753a37272a032a063703170531063b853b7a2b5b3a5)) = box30328_29_gram742_run32 := by decide +kernel

private def box30328_29_gram742_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram742_run32.bind (run row30328Orientation.signs 10 0x806565838073637287626052653272a0865063b8))).map Grid.toRows)
private def box30328_29_gram742_run64 : Option (Grid 12) := box30328_29_gram742_run64Rows.map Grid.ofRows
private theorem box30328_29_gram742_run64_eq : (box30328_29_gram742_run32.bind (run row30328Orientation.signs 10 0x806565838073637287626052653272a0865063b8)) = box30328_29_gram742_run64 := by decide +kernel

private theorem box30328_29_gram742_run : box30328_29_gram741_left.bind (run row30328Orientation.signs 74 0x806565838073637287626052653272a0865063b853b782b6b375658386738753a253825380536372a0728230b3105310321063b853b7b3a58673b07380738753a37272a032a063703170531063b853b7a2b5b3a58675b2756572a3723172a072607272a053103210a2b53172a07272a032a0b210b1a571a5a175a372a172a07272a032703120b3a7b0a771a5a172a07272a07120) = box30328_29_gram742_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x806565838073637287626052653272a0865063b853b782b6b375658386738753a253825380536372a0728230b3105310321063b853b7b3a58673b07380738753a37272a032a063703170531063b853b7a2b5b3a58675b2756572a3723172a072607272a053103210a2b53172a07272a032a0b210b1a571a5a175a372a172a07272a032703120b3a7b0a771a5a172a07272a07120 box30328_29_gram742_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x806565838073637287626052653272a0865063b853b782b6b375658386738753a253825380536372a0728230b3105310321063b853b7b3a58673b07380738753a37272a032a063703170531063b853b7a2b5b3a5 box30328_29_gram742_run32_eq (box30328_29_gram742_run64_eq))

def box30328_29_gram742 : Tree 12 := .close 74 0x806565838073637287626052653272a0865063b853b782b6b375658386738753a253825380536372a0728230b3105310321063b853b7b3a58673b07380738753a37272a032a063703170531063b853b7a2b5b3a58675b2756572a3723172a072607272a053103210a2b53172a07272a032a0b210b1a571a5a175a372a172a07272a032703120b3a7b0a771a5a172a07272a07120
private theorem box30328_29_gram742_checked : box30328_29_gram742.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram741_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram742_run (by decide +kernel)

private def box30328_29_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram741_right.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a37263726072653272a05310321063b853b7a2b5b2753172a072b271b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b3a7b2a7b0a7b2a6a0738073a672a07232707230))).map Grid.toRows)
private def box30328_29_gram743_run0 : Option (Grid 12) := box30328_29_gram743_run0Rows.map Grid.ofRows
private theorem box30328_29_gram743_run0_eq : (box30328_29_gram741_right.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a37263726072653272a05310321063b853b7a2b5b2753172a072b271b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b3a7b2a7b0a7b2a6a0738073a672a07232707230)) = box30328_29_gram743_run0 := by decide +kernel

private def box30328_29_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram743_run0.bind (run row30328Orientation.signs 12 0x763063b8b3a560738653a37263726072653272a053103210))).map Grid.toRows)
private def box30328_29_gram743_run32 : Option (Grid 12) := box30328_29_gram743_run32Rows.map Grid.ofRows
private theorem box30328_29_gram743_run32_eq : (box30328_29_gram743_run0.bind (run row30328Orientation.signs 12 0x763063b8b3a560738653a37263726072653272a053103210)) = box30328_29_gram743_run32 := by decide +kernel

private theorem box30328_29_gram743_run : box30328_29_gram741_right.bind (run row30328Orientation.signs 44 0x763063b8b3a560738653a37263726072653272a05310321063b853b7a2b5b2753172a072b271b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b3a7b2a7b0a7b2a6a0738073a672a07232707230) = box30328_29_gram743_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x763063b8b3a560738653a37263726072653272a05310321063b853b7a2b5b2753172a072b271b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b3a7b2a7b0a7b2a6a0738073a672a07232707230 box30328_29_gram743_run0_eq (box30328_29_gram743_run32_eq)

def box30328_29_gram743 : Tree 12 := .close 44 0x763063b8b3a560738653a37263726072653272a05310321063b853b7a2b5b2753172a072b271b3a072a032a0865071a56572a372a172a0726072b05272a0a12071203120b3a7b2a7b0a7b2a6a0738073a672a07232707230
private theorem box30328_29_gram743_checked : box30328_29_gram743.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram741_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram743_run (by decide +kernel)

def box30328_29_gram741 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (130578416770589) box30328_29_gram742 box30328_29_gram743
private theorem box30328_29_gram741_checked : box30328_29_gram741.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram737_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram741_run box30328_29_gram741_left_eq box30328_29_gram741_right_eq box30328_29_gram742_checked box30328_29_gram743_checked

def box30328_29_gram737 : Tree 12 := .split 5 0x807365a7b2a687b5ba75 0 5 (130578416770589) box30328_29_gram738 box30328_29_gram741
private theorem box30328_29_gram737_checked : box30328_29_gram737.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram727_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram737_run box30328_29_gram737_left_eq box30328_29_gram737_right_eq box30328_29_gram738_checked box30328_29_gram741_checked

def box30328_29_gram727 : Tree 12 := .split 2 0x63723270 5 7 (-149416916714766) box30328_29_gram728 box30328_29_gram737
private theorem box30328_29_gram727_checked : box30328_29_gram727.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram726_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram727_run box30328_29_gram727_left_eq box30328_29_gram727_right_eq box30328_29_gram728_checked box30328_29_gram737_checked

private def box30328_29_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram726_right.bind (run row30328Orientation.signs 10 0x605260a26572a37272a6a0738073a67232707230))).map Grid.toRows)
private def box30328_29_gram744_run0 : Option (Grid 12) := box30328_29_gram744_run0Rows.map Grid.ofRows
private theorem box30328_29_gram744_run0_eq : (box30328_29_gram726_right.bind (run row30328Orientation.signs 10 0x605260a26572a37272a6a0738073a67232707230)) = box30328_29_gram744_run0 := by decide +kernel

private theorem box30328_29_gram744_run : box30328_29_gram726_right.bind (run row30328Orientation.signs 10 0x605260a26572a37272a6a0738073a67232707230) = box30328_29_gram744_run0 :=
  box30328_29_gram744_run0_eq

private def box30328_29_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram744_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram744_left : Option (Grid 12) := box30328_29_gram744_leftRows.map Grid.ofRows
private theorem box30328_29_gram744_left_eq : splitChild? row30328Orientation.signs box30328_29_gram744_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram744_left := by decide +kernel

private def box30328_29_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram744_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram744_right : Option (Grid 12) := box30328_29_gram744_rightRows.map Grid.ofRows
private theorem box30328_29_gram744_right_eq : splitChild? row30328Orientation.signs box30328_29_gram744_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram744_right := by decide +kernel

private def box30328_29_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram744_left.bind (run row30328Orientation.signs 17 0x763063b886a0b3a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572))).map Grid.toRows)
private def box30328_29_gram745_run0 : Option (Grid 12) := box30328_29_gram745_run0Rows.map Grid.ofRows
private theorem box30328_29_gram745_run0_eq : (box30328_29_gram744_left.bind (run row30328Orientation.signs 17 0x763063b886a0b3a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572)) = box30328_29_gram745_run0 := by decide +kernel

private theorem box30328_29_gram745_run : box30328_29_gram744_left.bind (run row30328Orientation.signs 17 0x763063b886a0b3a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572) = box30328_29_gram745_run0 :=
  box30328_29_gram745_run0_eq

def box30328_29_gram745 : Tree 12 := .close 17 0x763063b886a0b3a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572
private theorem box30328_29_gram745_checked : box30328_29_gram745.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram744_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram745_run (by decide +kernel)

private def box30328_29_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram744_right.bind (run row30328Orientation.signs 32 0x8765876365726372327072607630652063b886756073b3a063a0873063b8a3b78052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram746_run0 : Option (Grid 12) := box30328_29_gram746_run0Rows.map Grid.ofRows
private theorem box30328_29_gram746_run0_eq : (box30328_29_gram744_right.bind (run row30328Orientation.signs 32 0x8765876365726372327072607630652063b886756073b3a063a0873063b8a3b78052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75)) = box30328_29_gram746_run0 := by decide +kernel

private theorem box30328_29_gram746_run : box30328_29_gram744_right.bind (run row30328Orientation.signs 32 0x8765876365726372327072607630652063b886756073b3a063a0873063b8a3b78052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75) = box30328_29_gram746_run0 :=
  box30328_29_gram746_run0_eq

def box30328_29_gram746 : Tree 12 := .close 32 0x8765876365726372327072607630652063b886756073b3a063a0873063b8a3b78052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75
private theorem box30328_29_gram746_checked : box30328_29_gram746.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram744_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram746_run (by decide +kernel)

def box30328_29_gram744 : Tree 12 := .split 10 0x605260a26572a37272a6a0738073a67232707230 5 7 (-149416916714766) box30328_29_gram745 box30328_29_gram746
private theorem box30328_29_gram744_checked : box30328_29_gram744.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram726_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram744_run box30328_29_gram744_left_eq box30328_29_gram744_right_eq box30328_29_gram745_checked box30328_29_gram746_checked

def box30328_29_gram726 : Tree 12 := .split 1 0x2150 0 7 (141828560338006) box30328_29_gram727 box30328_29_gram744
theorem box30328_29_gram726_checked : box30328_29_gram726.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram725_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram726_run box30328_29_gram726_left_eq box30328_29_gram726_right_eq box30328_29_gram727_checked box30328_29_gram744_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
