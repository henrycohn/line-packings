module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram482_right.bind (run row36647Orientation.signs 3 0x6194a9649864))).map Grid.toRows)
private def box36647_7_gram504_run0 : Option (Grid 11) := box36647_7_gram504_run0Rows.map Grid.ofRows
private theorem box36647_7_gram504_run0_eq : (box36647_7_gram482_right.bind (run row36647Orientation.signs 3 0x6194a9649864)) = box36647_7_gram504_run0 := by decide +kernel

private theorem box36647_7_gram504_run : box36647_7_gram482_right.bind (run row36647Orientation.signs 3 0x6194a9649864) = box36647_7_gram504_run0 :=
  box36647_7_gram504_run0_eq

private def box36647_7_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram504_run0 0 0 5 6 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram504_left : Option (Grid 11) := box36647_7_gram504_leftRows.map Grid.ofRows
private theorem box36647_7_gram504_left_eq : splitChild? row36647Orientation.signs box36647_7_gram504_run0 0 0 5 6 (45600282120599) false = box36647_7_gram504_left := by decide +kernel

private def box36647_7_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram504_run0 0 0 5 6 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram504_right : Option (Grid 11) := box36647_7_gram504_rightRows.map Grid.ofRows
private theorem box36647_7_gram504_right_eq : splitChild? row36647Orientation.signs box36647_7_gram504_run0 0 0 5 6 (45600282120599) true = box36647_7_gram504_right := by decide +kernel

private def box36647_7_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram504_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265))).map Grid.toRows)
private def box36647_7_gram505_run0 : Option (Grid 11) := box36647_7_gram505_run0Rows.map Grid.ofRows
private theorem box36647_7_gram505_run0_eq : (box36647_7_gram504_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265)) = box36647_7_gram505_run0 := by decide +kernel

private theorem box36647_7_gram505_run : box36647_7_gram504_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265) = box36647_7_gram505_run0 :=
  box36647_7_gram505_run0_eq

private def box36647_7_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram505_run0 0 0 4 5 (172313925735362) false).map Grid.toRows)
private def box36647_7_gram505_left : Option (Grid 11) := box36647_7_gram505_leftRows.map Grid.ofRows
private theorem box36647_7_gram505_left_eq : splitChild? row36647Orientation.signs box36647_7_gram505_run0 0 0 4 5 (172313925735362) false = box36647_7_gram505_left := by decide +kernel

private def box36647_7_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram505_run0 0 0 4 5 (172313925735362) true).map Grid.toRows)
private def box36647_7_gram505_right : Option (Grid 11) := box36647_7_gram505_rightRows.map Grid.ofRows
private theorem box36647_7_gram505_right_eq : splitChild? row36647Orientation.signs box36647_7_gram505_run0 0 0 4 5 (172313925735362) true = box36647_7_gram505_right := by decide +kernel

private def box36647_7_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram505_left.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_7_gram506_run0 : Option (Grid 11) := box36647_7_gram506_run0Rows.map Grid.ofRows
private theorem box36647_7_gram506_run0_eq : (box36647_7_gram505_left.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_7_gram506_run0 := by decide +kernel

private theorem box36647_7_gram506_run : box36647_7_gram505_left.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_7_gram506_run0 :=
  box36647_7_gram506_run0_eq

def box36647_7_gram506 : Tree 11 := .close 3 0x619491646154
private theorem box36647_7_gram506_checked : box36647_7_gram506.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram505_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram506_run (by decide +kernel)

private def box36647_7_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram505_right.bind (run row36647Orientation.signs 8 0x61545461645161a46194a46591a4a451))).map Grid.toRows)
private def box36647_7_gram507_run0 : Option (Grid 11) := box36647_7_gram507_run0Rows.map Grid.ofRows
private theorem box36647_7_gram507_run0_eq : (box36647_7_gram505_right.bind (run row36647Orientation.signs 8 0x61545461645161a46194a46591a4a451)) = box36647_7_gram507_run0 := by decide +kernel

private theorem box36647_7_gram507_run : box36647_7_gram505_right.bind (run row36647Orientation.signs 8 0x61545461645161a46194a46591a4a451) = box36647_7_gram507_run0 :=
  box36647_7_gram507_run0_eq

def box36647_7_gram507 : Tree 11 := .close 8 0x61545461645161a46194a46591a4a451
private theorem box36647_7_gram507_checked : box36647_7_gram507.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram505_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram507_run (by decide +kernel)

def box36647_7_gram505 : Tree 11 := .split 5 0x65a2a26565a261a5a265 4 5 (172313925735362) box36647_7_gram506 box36647_7_gram507
private theorem box36647_7_gram505_checked : box36647_7_gram505.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram504_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram505_run box36647_7_gram505_left_eq box36647_7_gram505_right_eq box36647_7_gram506_checked box36647_7_gram507_checked

private def box36647_7_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram504_right.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_7_gram508_run0 : Option (Grid 11) := box36647_7_gram508_run0Rows.map Grid.ofRows
private theorem box36647_7_gram508_run0_eq : (box36647_7_gram504_right.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_7_gram508_run0 := by decide +kernel

private theorem box36647_7_gram508_run : box36647_7_gram504_right.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_7_gram508_run0 :=
  box36647_7_gram508_run0_eq

private def box36647_7_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram508_run0 0 0 4 5 (172313925735362) false).map Grid.toRows)
private def box36647_7_gram508_left : Option (Grid 11) := box36647_7_gram508_leftRows.map Grid.ofRows
private theorem box36647_7_gram508_left_eq : splitChild? row36647Orientation.signs box36647_7_gram508_run0 0 0 4 5 (172313925735362) false = box36647_7_gram508_left := by decide +kernel

private def box36647_7_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram508_run0 0 0 4 5 (172313925735362) true).map Grid.toRows)
private def box36647_7_gram508_right : Option (Grid 11) := box36647_7_gram508_rightRows.map Grid.ofRows
private theorem box36647_7_gram508_right_eq : splitChild? row36647Orientation.signs box36647_7_gram508_run0 0 0 4 5 (172313925735362) true = box36647_7_gram508_right := by decide +kernel

private def box36647_7_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram508_left.bind (run row36647Orientation.signs 8 0x327081a97042a96142514051927661947154215461525042425191a476942154a961425121a691a461946152a96121a691a461949154))).map Grid.toRows)
private def box36647_7_gram509_run0 : Option (Grid 11) := box36647_7_gram509_run0Rows.map Grid.ofRows
private theorem box36647_7_gram509_run0_eq : (box36647_7_gram508_left.bind (run row36647Orientation.signs 8 0x327081a97042a96142514051927661947154215461525042425191a476942154a961425121a691a461946152a96121a691a461949154)) = box36647_7_gram509_run0 := by decide +kernel

private def box36647_7_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram509_run0.bind (run row36647Orientation.signs 8 0x327081a97042a96142514051927661947154215461525042425191a476942154a961425121a6))).map Grid.toRows)
private def box36647_7_gram509_run8 : Option (Grid 11) := box36647_7_gram509_run8Rows.map Grid.ofRows
private theorem box36647_7_gram509_run8_eq : (box36647_7_gram509_run0.bind (run row36647Orientation.signs 8 0x327081a97042a96142514051927661947154215461525042425191a476942154a961425121a6)) = box36647_7_gram509_run8 := by decide +kernel

private def box36647_7_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram509_run8.bind (run row36647Orientation.signs 8 0x327081a97042a9614251405192766194715421546152))).map Grid.toRows)
private def box36647_7_gram509_run16 : Option (Grid 11) := box36647_7_gram509_run16Rows.map Grid.ofRows
private theorem box36647_7_gram509_run16_eq : (box36647_7_gram509_run8.bind (run row36647Orientation.signs 8 0x327081a97042a9614251405192766194715421546152)) = box36647_7_gram509_run16 := by decide +kernel

private def box36647_7_gram509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram509_run16.bind (run row36647Orientation.signs 3 0x327081a97042))).map Grid.toRows)
private def box36647_7_gram509_run24 : Option (Grid 11) := box36647_7_gram509_run24Rows.map Grid.ofRows
private theorem box36647_7_gram509_run24_eq : (box36647_7_gram509_run16.bind (run row36647Orientation.signs 3 0x327081a97042)) = box36647_7_gram509_run24 := by decide +kernel

private theorem box36647_7_gram509_run : box36647_7_gram508_left.bind (run row36647Orientation.signs 27 0x327081a97042a96142514051927661947154215461525042425191a476942154a961425121a691a461946152a96121a691a461949154) = box36647_7_gram509_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x327081a97042a96142514051927661947154215461525042425191a476942154a961425121a691a461946152a96121a691a461949154 box36647_7_gram509_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x327081a97042a96142514051927661947154215461525042425191a476942154a961425121a6 box36647_7_gram509_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x327081a97042a9614251405192766194715421546152 box36647_7_gram509_run16_eq (box36647_7_gram509_run24_eq)))

private def box36647_7_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram509_run24 0 0 4 6 (-121628468289458) false).map Grid.toRows)
private def box36647_7_gram509_left : Option (Grid 11) := box36647_7_gram509_leftRows.map Grid.ofRows
private theorem box36647_7_gram509_left_eq : splitChild? row36647Orientation.signs box36647_7_gram509_run24 0 0 4 6 (-121628468289458) false = box36647_7_gram509_left := by decide +kernel

private def box36647_7_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram509_run24 0 0 4 6 (-121628468289458) true).map Grid.toRows)
private def box36647_7_gram509_right : Option (Grid 11) := box36647_7_gram509_rightRows.map Grid.ofRows
private theorem box36647_7_gram509_right_eq : splitChild? row36647Orientation.signs box36647_7_gram509_run24 0 0 4 6 (-121628468289458) true = box36647_7_gram509_right := by decide +kernel

private def box36647_7_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram509_left.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a265716561a4a26492646152654293a1a7917691a961a46142516541312021a6429692a491a461a4a462))).map Grid.toRows)
private def box36647_7_gram510_run0 : Option (Grid 11) := box36647_7_gram510_run0Rows.map Grid.ofRows
private theorem box36647_7_gram510_run0_eq : (box36647_7_gram509_left.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a265716561a4a26492646152654293a1a7917691a961a46142516541312021a6429692a491a461a4a462)) = box36647_7_gram510_run0 := by decide +kernel

private def box36647_7_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram510_run0.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a265716561a4a26492646152654293a1a7917691a961a4614251))).map Grid.toRows)
private def box36647_7_gram510_run8 : Option (Grid 11) := box36647_7_gram510_run8Rows.map Grid.ofRows
private theorem box36647_7_gram510_run8_eq : (box36647_7_gram510_run0.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a265716561a4a26492646152654293a1a7917691a961a4614251)) = box36647_7_gram510_run8 := by decide +kernel

private def box36647_7_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram510_run8.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a265716561a4a2649264))).map Grid.toRows)
private def box36647_7_gram510_run16 : Option (Grid 11) := box36647_7_gram510_run16Rows.map Grid.ofRows
private theorem box36647_7_gram510_run16_eq : (box36647_7_gram510_run8.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a265716561a4a2649264)) = box36647_7_gram510_run16 := by decide +kernel

private def box36647_7_gram510_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram510_run16.bind (run row36647Orientation.signs 8 0x40314321402131203210329731974296))).map Grid.toRows)
private def box36647_7_gram510_run24 : Option (Grid 11) := box36647_7_gram510_run24Rows.map Grid.ofRows
private theorem box36647_7_gram510_run24_eq : (box36647_7_gram510_run16.bind (run row36647Orientation.signs 8 0x40314321402131203210329731974296)) = box36647_7_gram510_run24 := by decide +kernel

private theorem box36647_7_gram510_run : box36647_7_gram509_left.bind (run row36647Orientation.signs 32 0x403143214021312032103297319742962196927672a5a265716561a4a26492646152654293a1a7917691a961a46142516541312021a6429692a491a461a4a462) = box36647_7_gram510_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x403143214021312032103297319742962196927672a5a265716561a4a26492646152654293a1a7917691a961a46142516541312021a6429692a491a461a4a462 box36647_7_gram510_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x403143214021312032103297319742962196927672a5a265716561a4a26492646152654293a1a7917691a961a4614251 box36647_7_gram510_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x403143214021312032103297319742962196927672a5a265716561a4a2649264 box36647_7_gram510_run16_eq (box36647_7_gram510_run24_eq)))

def box36647_7_gram510 : Tree 11 := .close 32 0x403143214021312032103297319742962196927672a5a265716561a4a26492646152654293a1a7917691a961a46142516541312021a6429692a491a461a4a462
private theorem box36647_7_gram510_checked : box36647_7_gram510.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram509_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram510_run (by decide +kernel)

private def box36647_7_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram509_right.bind (run row36647Orientation.signs 7 0x8164865461545462645265426541))).map Grid.toRows)
private def box36647_7_gram511_run0 : Option (Grid 11) := box36647_7_gram511_run0Rows.map Grid.ofRows
private theorem box36647_7_gram511_run0_eq : (box36647_7_gram509_right.bind (run row36647Orientation.signs 7 0x8164865461545462645265426541)) = box36647_7_gram511_run0 := by decide +kernel

private theorem box36647_7_gram511_run : box36647_7_gram509_right.bind (run row36647Orientation.signs 7 0x8164865461545462645265426541) = box36647_7_gram511_run0 :=
  box36647_7_gram511_run0_eq

def box36647_7_gram511 : Tree 11 := .close 7 0x8164865461545462645265426541
private theorem box36647_7_gram511_checked : box36647_7_gram511.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram509_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram511_run (by decide +kernel)

def box36647_7_gram509 : Tree 11 := .split 27 0x327081a97042a96142514051927661947154215461525042425191a476942154a961425121a691a461946152a96121a691a461949154 4 6 (-121628468289458) box36647_7_gram510 box36647_7_gram511
private theorem box36647_7_gram509_checked : box36647_7_gram509.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram508_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram509_run box36647_7_gram509_left_eq box36647_7_gram509_right_eq box36647_7_gram510_checked box36647_7_gram511_checked

private def box36647_7_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram508_right.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541))).map Grid.toRows)
private def box36647_7_gram512_run0 : Option (Grid 11) := box36647_7_gram512_run0Rows.map Grid.ofRows
private theorem box36647_7_gram512_run0_eq : (box36647_7_gram508_right.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541)) = box36647_7_gram512_run0 := by decide +kernel

private def box36647_7_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram512_run0.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4619471546152a961745121a9927691a4))).map Grid.toRows)
private def box36647_7_gram512_run8 : Option (Grid 11) := box36647_7_gram512_run8Rows.map Grid.ofRows
private theorem box36647_7_gram512_run8_eq : (box36647_7_gram512_run0.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4619471546152a961745121a9927691a4)) = box36647_7_gram512_run8 := by decide +kernel

private def box36647_7_gram512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram512_run8.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4))).map Grid.toRows)
private def box36647_7_gram512_run16 : Option (Grid 11) := box36647_7_gram512_run16Rows.map Grid.ofRows
private theorem box36647_7_gram512_run16_eq : (box36647_7_gram512_run8.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4)) = box36647_7_gram512_run16 := by decide +kernel

private def box36647_7_gram512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram512_run16.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a482546152))).map Grid.toRows)
private def box36647_7_gram512_run24 : Option (Grid 11) := box36647_7_gram512_run24Rows.map Grid.ofRows
private theorem box36647_7_gram512_run24_eq : (box36647_7_gram512_run16.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a482546152)) = box36647_7_gram512_run24 := by decide +kernel

private def box36647_7_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram512_run24.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a46131203210))).map Grid.toRows)
private def box36647_7_gram512_run32 : Option (Grid 11) := box36647_7_gram512_run32Rows.map Grid.ofRows
private theorem box36647_7_gram512_run32_eq : (box36647_7_gram512_run24.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a46131203210)) = box36647_7_gram512_run32 := by decide +kernel

private def box36647_7_gram512_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram512_run32.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a4))).map Grid.toRows)
private def box36647_7_gram512_run40 : Option (Grid 11) := box36647_7_gram512_run40Rows.map Grid.ofRows
private theorem box36647_7_gram512_run40_eq : (box36647_7_gram512_run32.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a4)) = box36647_7_gram512_run40 := by decide +kernel

private def box36647_7_gram512_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram512_run40.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a8))).map Grid.toRows)
private def box36647_7_gram512_run48 : Option (Grid 11) := box36647_7_gram512_run48Rows.map Grid.ofRows
private theorem box36647_7_gram512_run48_eq : (box36647_7_gram512_run40.bind (run row36647Orientation.signs 8 0x827585638263726386726372873276918541321063a8)) = box36647_7_gram512_run48 := by decide +kernel

private def box36647_7_gram512_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram512_run48.bind (run row36647Orientation.signs 3 0x827585638263))).map Grid.toRows)
private def box36647_7_gram512_run56 : Option (Grid 11) := box36647_7_gram512_run56Rows.map Grid.ofRows
private theorem box36647_7_gram512_run56_eq : (box36647_7_gram512_run48.bind (run row36647Orientation.signs 3 0x827585638263)) = box36647_7_gram512_run56 := by decide +kernel

private theorem box36647_7_gram512_run : box36647_7_gram508_right.bind (run row36647Orientation.signs 59 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541) = box36647_7_gram512_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541 box36647_7_gram512_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4619471546152a961745121a9927691a4 box36647_7_gram512_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4 box36647_7_gram512_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a482546152 box36647_7_gram512_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a46131203210 box36647_7_gram512_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a4 box36647_7_gram512_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x827585638263726386726372873276918541321063a8 box36647_7_gram512_run48_eq (box36647_7_gram512_run56_eq)))))))

def box36647_7_gram512 : Tree 11 := .close 59 0x827585638263726386726372873276918541321063a85397319795a682a6716586a491a461a464a193a17691a391a961a4613120321081a621a6716586a491a461a4825461527691a961a4614251312021a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541
private theorem box36647_7_gram512_checked : box36647_7_gram512.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram508_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram512_run (by decide +kernel)

def box36647_7_gram508 : Tree 11 := .split 3 0x42a6a2656152 4 5 (172313925735362) box36647_7_gram509 box36647_7_gram512
private theorem box36647_7_gram508_checked : box36647_7_gram508.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram504_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram508_run box36647_7_gram508_left_eq box36647_7_gram508_right_eq box36647_7_gram509_checked box36647_7_gram512_checked

def box36647_7_gram504 : Tree 11 := .split 3 0x6194a9649864 5 6 (45600282120599) box36647_7_gram505 box36647_7_gram508
theorem box36647_7_gram504_checked : box36647_7_gram504.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram482_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram504_run box36647_7_gram504_left_eq box36647_7_gram504_right_eq box36647_7_gram505_checked box36647_7_gram508_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
