module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box02.Bounds

/-! # Gram checks for row 22706 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram0_left.bind (run row22706Orientation.signs 8 0x50212130321021532130321021533210))).map Grid.toRows)
private def box22706_2_gram1_run0 : Option (Grid 12) := box22706_2_gram1_run0Rows.map Grid.ofRows
private theorem box22706_2_gram1_run0_eq : (box22706_2_gram0_left.bind (run row22706Orientation.signs 8 0x50212130321021532130321021533210)) = box22706_2_gram1_run0 := by decide +kernel

private theorem box22706_2_gram1_run : box22706_2_gram0_left.bind (run row22706Orientation.signs 8 0x50212130321021532130321021533210) = box22706_2_gram1_run0 :=
  box22706_2_gram1_run0_eq

private def box22706_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram1_run0 0 0 4 5 (66588335732533) false).map Grid.toRows)
private def box22706_2_gram1_left : Option (Grid 12) := box22706_2_gram1_leftRows.map Grid.ofRows
private theorem box22706_2_gram1_left_eq : splitChild? row22706Orientation.signs box22706_2_gram1_run0 0 0 4 5 (66588335732533) false = box22706_2_gram1_left := by decide +kernel

private def box22706_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram1_run0 0 0 4 5 (66588335732533) true).map Grid.toRows)
private def box22706_2_gram1_right : Option (Grid 12) := box22706_2_gram1_rightRows.map Grid.ofRows
private theorem box22706_2_gram1_right_eq : splitChild? row22706Orientation.signs box22706_2_gram1_run0 0 0 4 5 (66588335732533) true = box22706_2_gram1_right := by decide +kernel

private def box22706_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram1_left.bind (run row22706Orientation.signs 32 0x4096647575647654605490a37532a051a34132a0649043957694506497547354a154605495a390a3a2539562753254a1a051a34192a032a06490a940654050647354a15490a3a25354a1a051a341a1544351))).map Grid.toRows)
private def box22706_2_gram2_run0 : Option (Grid 12) := box22706_2_gram2_run0Rows.map Grid.ofRows
private theorem box22706_2_gram2_run0_eq : (box22706_2_gram1_left.bind (run row22706Orientation.signs 32 0x4096647575647654605490a37532a051a34132a0649043957694506497547354a154605495a390a3a2539562753254a1a051a34192a032a06490a940654050647354a15490a3a25354a1a051a341a1544351)) = box22706_2_gram2_run0 := by decide +kernel

private def box22706_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram2_run0.bind (run row22706Orientation.signs 9 0x4096647575647654605490a37532a051a341))).map Grid.toRows)
private def box22706_2_gram2_run32 : Option (Grid 12) := box22706_2_gram2_run32Rows.map Grid.ofRows
private theorem box22706_2_gram2_run32_eq : (box22706_2_gram2_run0.bind (run row22706Orientation.signs 9 0x4096647575647654605490a37532a051a341)) = box22706_2_gram2_run32 := by decide +kernel

private theorem box22706_2_gram2_run : box22706_2_gram1_left.bind (run row22706Orientation.signs 41 0x4096647575647654605490a37532a051a34132a0649043957694506497547354a154605495a390a3a2539562753254a1a051a34192a032a06490a940654050647354a15490a3a25354a1a051a341a1544351) = box22706_2_gram2_run32 :=
  run_from_eq row22706Orientation.signs 32 9 0x4096647575647654605490a37532a051a34132a0649043957694506497547354a154605495a390a3a2539562753254a1a051a34192a032a06490a940654050647354a15490a3a25354a1a051a341a1544351 box22706_2_gram2_run0_eq (box22706_2_gram2_run32_eq)

def box22706_2_gram2 : Tree 12 := .close 41 0x4096647575647654605490a37532a051a34132a0649043957694506497547354a154605495a390a3a2539562753254a1a051a34192a032a06490a940654050647354a15490a3a25354a1a051a341a1544351
private theorem box22706_2_gram2_checked : box22706_2_gram2.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram2_run (by decide +kernel)

private def box22706_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154))).map Grid.toRows)
private def box22706_2_gram3_run0 : Option (Grid 12) := box22706_2_gram3_run0Rows.map Grid.ofRows
private theorem box22706_2_gram3_run0_eq : (box22706_2_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154)) = box22706_2_gram3_run0 := by decide +kernel

private theorem box22706_2_gram3_run : box22706_2_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154) = box22706_2_gram3_run0 :=
  box22706_2_gram3_run0_eq

private def box22706_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram3_run0 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box22706_2_gram3_left : Option (Grid 12) := box22706_2_gram3_leftRows.map Grid.ofRows
private theorem box22706_2_gram3_left_eq : splitChild? row22706Orientation.signs box22706_2_gram3_run0 0 0 0 5 (161737369898638) false = box22706_2_gram3_left := by decide +kernel

private def box22706_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram3_run0 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box22706_2_gram3_right : Option (Grid 12) := box22706_2_gram3_rightRows.map Grid.ofRows
private theorem box22706_2_gram3_right_eq : splitChild? row22706Orientation.signs box22706_2_gram3_run0 0 0 0 5 (161737369898638) true = box22706_2_gram3_right := by decide +kernel

private def box22706_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram3_left.bind (run row22706Orientation.signs 32 0xa0b6a054b083b3a2b06260524051a341502154602150a640654021303210b2a6a395a974a75497549753a2537532a75173514351a0514051a341a32150216490956054602150a64095406540213053103210a25395626052753273514351a0514051a341502164902150213053203210605243518051502121506540))).map Grid.toRows)
private def box22706_2_gram4_run0 : Option (Grid 12) := box22706_2_gram4_run0Rows.map Grid.ofRows
private theorem box22706_2_gram4_run0_eq : (box22706_2_gram3_left.bind (run row22706Orientation.signs 32 0xa0b6a054b083b3a2b06260524051a341502154602150a640654021303210b2a6a395a974a75497549753a2537532a75173514351a0514051a341a32150216490956054602150a64095406540213053103210a25395626052753273514351a0514051a341502164902150213053203210605243518051502121506540)) = box22706_2_gram4_run0 := by decide +kernel

private def box22706_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram4_run0.bind (run row22706Orientation.signs 30 0xa0b6a054b083b3a2b06260524051a341502154602150a640654021303210b2a6a395a974a75497549753a2537532a75173514351a0514051a341a321))).map Grid.toRows)
private def box22706_2_gram4_run32 : Option (Grid 12) := box22706_2_gram4_run32Rows.map Grid.ofRows
private theorem box22706_2_gram4_run32_eq : (box22706_2_gram4_run0.bind (run row22706Orientation.signs 30 0xa0b6a054b083b3a2b06260524051a341502154602150a640654021303210b2a6a395a974a75497549753a2537532a75173514351a0514051a341a321)) = box22706_2_gram4_run32 := by decide +kernel

private theorem box22706_2_gram4_run : box22706_2_gram3_left.bind (run row22706Orientation.signs 62 0xa0b6a054b083b3a2b06260524051a341502154602150a640654021303210b2a6a395a974a75497549753a2537532a75173514351a0514051a341a32150216490956054602150a64095406540213053103210a25395626052753273514351a0514051a341502164902150213053203210605243518051502121506540) = box22706_2_gram4_run32 :=
  run_from_eq row22706Orientation.signs 32 30 0xa0b6a054b083b3a2b06260524051a341502154602150a640654021303210b2a6a395a974a75497549753a2537532a75173514351a0514051a341a32150216490956054602150a64095406540213053103210a25395626052753273514351a0514051a341502164902150213053203210605243518051502121506540 box22706_2_gram4_run0_eq (box22706_2_gram4_run32_eq)

def box22706_2_gram4 : Tree 12 := .close 62 0xa0b6a054b083b3a2b06260524051a341502154602150a640654021303210b2a6a395a974a75497549753a2537532a75173514351a0514051a341a32150216490956054602150a64095406540213053103210a25395626052753273514351a0514051a341502164902150213053203210605243518051502121506540
private theorem box22706_2_gram4_checked : box22706_2_gram4.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram4_run (by decide +kernel)

private def box22706_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram3_right.bind (run row22706Orientation.signs 1 0x3210))).map Grid.toRows)
private def box22706_2_gram5_run0 : Option (Grid 12) := box22706_2_gram5_run0Rows.map Grid.ofRows
private theorem box22706_2_gram5_run0_eq : (box22706_2_gram3_right.bind (run row22706Orientation.signs 1 0x3210)) = box22706_2_gram5_run0 := by decide +kernel

private theorem box22706_2_gram5_run : box22706_2_gram3_right.bind (run row22706Orientation.signs 1 0x3210) = box22706_2_gram5_run0 :=
  box22706_2_gram5_run0_eq

private def box22706_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram5_run0 0 0 4 5 (89639644920329) false).map Grid.toRows)
private def box22706_2_gram5_left : Option (Grid 12) := box22706_2_gram5_leftRows.map Grid.ofRows
private theorem box22706_2_gram5_left_eq : splitChild? row22706Orientation.signs box22706_2_gram5_run0 0 0 4 5 (89639644920329) false = box22706_2_gram5_left := by decide +kernel

private def box22706_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram5_run0 0 0 4 5 (89639644920329) true).map Grid.toRows)
private def box22706_2_gram5_right : Option (Grid 12) := box22706_2_gram5_rightRows.map Grid.ofRows
private theorem box22706_2_gram5_right_eq : splitChild? row22706Orientation.signs box22706_2_gram5_run0 0 0 4 5 (89639644920329) true = box22706_2_gram5_right := by decide +kernel

private def box22706_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram5_left.bind (run row22706Orientation.signs 5 0xa751a341a15443514051))).map Grid.toRows)
private def box22706_2_gram6_run0 : Option (Grid 12) := box22706_2_gram6_run0Rows.map Grid.ofRows
private theorem box22706_2_gram6_run0_eq : (box22706_2_gram5_left.bind (run row22706Orientation.signs 5 0xa751a341a15443514051)) = box22706_2_gram6_run0 := by decide +kernel

private theorem box22706_2_gram6_run : box22706_2_gram5_left.bind (run row22706Orientation.signs 5 0xa751a341a15443514051) = box22706_2_gram6_run0 :=
  box22706_2_gram6_run0_eq

private def box22706_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram6_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box22706_2_gram6_left : Option (Grid 12) := box22706_2_gram6_leftRows.map Grid.ofRows
private theorem box22706_2_gram6_left_eq : splitChild? row22706Orientation.signs box22706_2_gram6_run0 0 0 0 5 (183316780378975) false = box22706_2_gram6_left := by decide +kernel

private def box22706_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram6_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box22706_2_gram6_right : Option (Grid 12) := box22706_2_gram6_rightRows.map Grid.ofRows
private theorem box22706_2_gram6_right_eq : splitChild? row22706Orientation.signs box22706_2_gram6_run0 0 0 0 5 (183316780378975) true = box22706_2_gram6_right := by decide +kernel

private def box22706_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram6_left.bind (run row22706Orientation.signs 32 0xa06460544031a6b064b0b4a06490a0b6b0964395a674a75476546054b083b9a2b3a29562b062605276427532a3414231403192a064904260a64065403210b2a643956054a253215395626052a341a32192a06490a940a640654021303210a2536052a35173514351a051805140513250215065405310))).map Grid.toRows)
private def box22706_2_gram7_run0 : Option (Grid 12) := box22706_2_gram7_run0Rows.map Grid.ofRows
private theorem box22706_2_gram7_run0_eq : (box22706_2_gram6_left.bind (run row22706Orientation.signs 32 0xa06460544031a6b064b0b4a06490a0b6b0964395a674a75476546054b083b9a2b3a29562b062605276427532a3414231403192a064904260a64065403210b2a643956054a253215395626052a341a32192a06490a940a640654021303210a2536052a35173514351a051805140513250215065405310)) = box22706_2_gram7_run0 := by decide +kernel

private def box22706_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram7_run0.bind (run row22706Orientation.signs 27 0xa06460544031a6b064b0b4a06490a0b6b0964395a674a75476546054b083b9a2b3a29562b062605276427532a3414231403192a06490))).map Grid.toRows)
private def box22706_2_gram7_run32 : Option (Grid 12) := box22706_2_gram7_run32Rows.map Grid.ofRows
private theorem box22706_2_gram7_run32_eq : (box22706_2_gram7_run0.bind (run row22706Orientation.signs 27 0xa06460544031a6b064b0b4a06490a0b6b0964395a674a75476546054b083b9a2b3a29562b062605276427532a3414231403192a06490)) = box22706_2_gram7_run32 := by decide +kernel

private theorem box22706_2_gram7_run : box22706_2_gram6_left.bind (run row22706Orientation.signs 59 0xa06460544031a6b064b0b4a06490a0b6b0964395a674a75476546054b083b9a2b3a29562b062605276427532a3414231403192a064904260a64065403210b2a643956054a253215395626052a341a32192a06490a940a640654021303210a2536052a35173514351a051805140513250215065405310) = box22706_2_gram7_run32 :=
  run_from_eq row22706Orientation.signs 32 27 0xa06460544031a6b064b0b4a06490a0b6b0964395a674a75476546054b083b9a2b3a29562b062605276427532a3414231403192a064904260a64065403210b2a643956054a253215395626052a341a32192a06490a940a640654021303210a2536052a35173514351a051805140513250215065405310 box22706_2_gram7_run0_eq (box22706_2_gram7_run32_eq)

def box22706_2_gram7 : Tree 12 := .close 59 0xa06460544031a6b064b0b4a06490a0b6b0964395a674a75476546054b083b9a2b3a29562b062605276427532a3414231403192a064904260a64065403210b2a643956054a253215395626052a341a32192a06490a940a640654021303210a2536052a35173514351a051805140513250215065405310
private theorem box22706_2_gram7_checked : box22706_2_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram7_run (by decide +kernel)

private def box22706_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram6_right.bind (run row22706Orientation.signs 26 0x92a33210b2a6b1a5a2532153b5a2956292a0a6403210b2a692a3a25321536490a940a64061526052a351a0514051215065405310))).map Grid.toRows)
private def box22706_2_gram8_run0 : Option (Grid 12) := box22706_2_gram8_run0Rows.map Grid.ofRows
private theorem box22706_2_gram8_run0_eq : (box22706_2_gram6_right.bind (run row22706Orientation.signs 26 0x92a33210b2a6b1a5a2532153b5a2956292a0a6403210b2a692a3a25321536490a940a64061526052a351a0514051215065405310)) = box22706_2_gram8_run0 := by decide +kernel

private theorem box22706_2_gram8_run : box22706_2_gram6_right.bind (run row22706Orientation.signs 26 0x92a33210b2a6b1a5a2532153b5a2956292a0a6403210b2a692a3a25321536490a940a64061526052a351a0514051215065405310) = box22706_2_gram8_run0 :=
  box22706_2_gram8_run0_eq

private def box22706_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram8_run0 0 0 4 5 (78113990326431) false).map Grid.toRows)
private def box22706_2_gram8_left : Option (Grid 12) := box22706_2_gram8_leftRows.map Grid.ofRows
private theorem box22706_2_gram8_left_eq : splitChild? row22706Orientation.signs box22706_2_gram8_run0 0 0 4 5 (78113990326431) false = box22706_2_gram8_left := by decide +kernel

private def box22706_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram8_run0 0 0 4 5 (78113990326431) true).map Grid.toRows)
private def box22706_2_gram8_right : Option (Grid 12) := box22706_2_gram8_rightRows.map Grid.ofRows
private theorem box22706_2_gram8_right_eq : splitChild? row22706Orientation.signs box22706_2_gram8_run0 0 0 4 5 (78113990326431) true = box22706_2_gram8_right := by decide +kernel

private def box22706_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram8_left.bind (run row22706Orientation.signs 32 0xa6b8a8b6a8328671a341a64086ba43956175a674765495627642a832753232a064904260a64092a390a3a253425360528271a051a341439571a4a7547354a154435140516540))).map Grid.toRows)
private def box22706_2_gram9_run0 : Option (Grid 12) := box22706_2_gram9_run0Rows.map Grid.ofRows
private theorem box22706_2_gram9_run0_eq : (box22706_2_gram8_left.bind (run row22706Orientation.signs 32 0xa6b8a8b6a8328671a341a64086ba43956175a674765495627642a832753232a064904260a64092a390a3a253425360528271a051a341439571a4a7547354a154435140516540)) = box22706_2_gram9_run0 := by decide +kernel

private def box22706_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram9_run0.bind (run row22706Orientation.signs 3 0xa6b8a8b6a832))).map Grid.toRows)
private def box22706_2_gram9_run32 : Option (Grid 12) := box22706_2_gram9_run32Rows.map Grid.ofRows
private theorem box22706_2_gram9_run32_eq : (box22706_2_gram9_run0.bind (run row22706Orientation.signs 3 0xa6b8a8b6a832)) = box22706_2_gram9_run32 := by decide +kernel

private theorem box22706_2_gram9_run : box22706_2_gram8_left.bind (run row22706Orientation.signs 35 0xa6b8a8b6a8328671a341a64086ba43956175a674765495627642a832753232a064904260a64092a390a3a253425360528271a051a341439571a4a7547354a154435140516540) = box22706_2_gram9_run32 :=
  run_from_eq row22706Orientation.signs 32 3 0xa6b8a8b6a8328671a341a64086ba43956175a674765495627642a832753232a064904260a64092a390a3a253425360528271a051a341439571a4a7547354a154435140516540 box22706_2_gram9_run0_eq (box22706_2_gram9_run32_eq)

def box22706_2_gram9 : Tree 12 := .close 35 0xa6b8a8b6a8328671a341a64086ba43956175a674765495627642a832753232a064904260a64092a390a3a253425360528271a051a341439571a4a7547354a154435140516540
private theorem box22706_2_gram9_checked : box22706_2_gram9.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram9_run (by decide +kernel)

private def box22706_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram8_right.bind (run row22706Orientation.signs 32 0x21b821b7b187b296b7a4b9a2b1a2b78192a0b46082bab296b083a253b9a2b3a2b1a2806192a032a06490a94086bab29661a592a3a253b9a26052a8328271a051a34192a0a940a640654071a4a754a1546154a05443514051))).map Grid.toRows)
private def box22706_2_gram10_run0 : Option (Grid 12) := box22706_2_gram10_run0Rows.map Grid.ofRows
private theorem box22706_2_gram10_run0_eq : (box22706_2_gram8_right.bind (run row22706Orientation.signs 32 0x21b821b7b187b296b7a4b9a2b1a2b78192a0b46082bab296b083a253b9a2b3a2b1a2806192a032a06490a94086bab29661a592a3a253b9a26052a8328271a051a34192a0a940a640654071a4a754a1546154a05443514051)) = box22706_2_gram10_run0 := by decide +kernel

private def box22706_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram10_run0.bind (run row22706Orientation.signs 12 0x21b821b7b187b296b7a4b9a2b1a2b78192a0b46082bab296))).map Grid.toRows)
private def box22706_2_gram10_run32 : Option (Grid 12) := box22706_2_gram10_run32Rows.map Grid.ofRows
private theorem box22706_2_gram10_run32_eq : (box22706_2_gram10_run0.bind (run row22706Orientation.signs 12 0x21b821b7b187b296b7a4b9a2b1a2b78192a0b46082bab296)) = box22706_2_gram10_run32 := by decide +kernel

private theorem box22706_2_gram10_run : box22706_2_gram8_right.bind (run row22706Orientation.signs 44 0x21b821b7b187b296b7a4b9a2b1a2b78192a0b46082bab296b083a253b9a2b3a2b1a2806192a032a06490a94086bab29661a592a3a253b9a26052a8328271a051a34192a0a940a640654071a4a754a1546154a05443514051) = box22706_2_gram10_run32 :=
  run_from_eq row22706Orientation.signs 32 12 0x21b821b7b187b296b7a4b9a2b1a2b78192a0b46082bab296b083a253b9a2b3a2b1a2806192a032a06490a94086bab29661a592a3a253b9a26052a8328271a051a34192a0a940a640654071a4a754a1546154a05443514051 box22706_2_gram10_run0_eq (box22706_2_gram10_run32_eq)

def box22706_2_gram10 : Tree 12 := .close 44 0x21b821b7b187b296b7a4b9a2b1a2b78192a0b46082bab296b083a253b9a2b3a2b1a2806192a032a06490a94086bab29661a592a3a253b9a26052a8328271a051a34192a0a940a640654071a4a754a1546154a05443514051
private theorem box22706_2_gram10_checked : box22706_2_gram10.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box22706_2_gram10_run (by decide +kernel)

def box22706_2_gram8 : Tree 12 := .split 26 0x92a33210b2a6b1a5a2532153b5a2956292a0a6403210b2a692a3a25321536490a940a64061526052a351a0514051215065405310 4 5 (78113990326431) box22706_2_gram9 box22706_2_gram10
private theorem box22706_2_gram8_checked : box22706_2_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram8_run box22706_2_gram8_left_eq box22706_2_gram8_right_eq box22706_2_gram9_checked box22706_2_gram10_checked

def box22706_2_gram6 : Tree 12 := .split 5 0xa751a341a15443514051 0 5 (183316780378975) box22706_2_gram7 box22706_2_gram8
private theorem box22706_2_gram6_checked : box22706_2_gram6.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box22706_2_gram6_run box22706_2_gram6_left_eq box22706_2_gram6_right_eq box22706_2_gram7_checked box22706_2_gram8_checked

private def box22706_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram5_right.bind (run row22706Orientation.signs 5 0xa751a3416490a1544051))).map Grid.toRows)
private def box22706_2_gram11_run0 : Option (Grid 12) := box22706_2_gram11_run0Rows.map Grid.ofRows
private theorem box22706_2_gram11_run0_eq : (box22706_2_gram5_right.bind (run row22706Orientation.signs 5 0xa751a3416490a1544051)) = box22706_2_gram11_run0 := by decide +kernel

private theorem box22706_2_gram11_run : box22706_2_gram5_right.bind (run row22706Orientation.signs 5 0xa751a3416490a1544051) = box22706_2_gram11_run0 :=
  box22706_2_gram11_run0_eq

private def box22706_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram11_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box22706_2_gram11_left : Option (Grid 12) := box22706_2_gram11_leftRows.map Grid.ofRows
private theorem box22706_2_gram11_left_eq : splitChild? row22706Orientation.signs box22706_2_gram11_run0 0 0 0 5 (183316780378975) false = box22706_2_gram11_left := by decide +kernel

private def box22706_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram11_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box22706_2_gram11_right : Option (Grid 12) := box22706_2_gram11_rightRows.map Grid.ofRows
private theorem box22706_2_gram11_right_eq : splitChild? row22706Orientation.signs box22706_2_gram11_run0 0 0 0 5 (183316780378975) true = box22706_2_gram11_right := by decide +kernel

private def box22706_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram11_left.bind (run row22706Orientation.signs 32 0xa6b0a640a0b6b083b3a2b06260528051a321a64065403210b2a6a2538571a3416490a6402130321071a4a7546052753273514351a05140513250215065405310))).map Grid.toRows)
private def box22706_2_gram12_run0 : Option (Grid 12) := box22706_2_gram12_run0Rows.map Grid.ofRows
private theorem box22706_2_gram12_run0_eq : (box22706_2_gram11_left.bind (run row22706Orientation.signs 32 0xa6b0a640a0b6b083b3a2b06260528051a321a64065403210b2a6a2538571a3416490a6402130321071a4a7546052753273514351a05140513250215065405310)) = box22706_2_gram12_run0 := by decide +kernel

private theorem box22706_2_gram12_run : box22706_2_gram11_left.bind (run row22706Orientation.signs 32 0xa6b0a640a0b6b083b3a2b06260528051a321a64065403210b2a6a2538571a3416490a6402130321071a4a7546052753273514351a05140513250215065405310) = box22706_2_gram12_run0 :=
  box22706_2_gram12_run0_eq

def box22706_2_gram12 : Tree 12 := .close 32 0xa6b0a640a0b6b083b3a2b06260528051a321a64065403210b2a6a2538571a3416490a6402130321071a4a7546052753273514351a05140513250215065405310
private theorem box22706_2_gram12_checked : box22706_2_gram12.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram12_run (by decide +kernel)

private def box22706_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram11_right.bind (run row22706Orientation.signs 15 0x3210b2a6a253215332102153a64032102153a351a0514051a32121505310))).map Grid.toRows)
private def box22706_2_gram13_run0 : Option (Grid 12) := box22706_2_gram13_run0Rows.map Grid.ofRows
private theorem box22706_2_gram13_run0_eq : (box22706_2_gram11_right.bind (run row22706Orientation.signs 15 0x3210b2a6a253215332102153a64032102153a351a0514051a32121505310)) = box22706_2_gram13_run0 := by decide +kernel

private theorem box22706_2_gram13_run : box22706_2_gram11_right.bind (run row22706Orientation.signs 15 0x3210b2a6a253215332102153a64032102153a351a0514051a32121505310) = box22706_2_gram13_run0 :=
  box22706_2_gram13_run0_eq

private def box22706_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram13_run0 0 0 4 5 (101165299514227) false).map Grid.toRows)
private def box22706_2_gram13_left : Option (Grid 12) := box22706_2_gram13_leftRows.map Grid.ofRows
private theorem box22706_2_gram13_left_eq : splitChild? row22706Orientation.signs box22706_2_gram13_run0 0 0 4 5 (101165299514227) false = box22706_2_gram13_left := by decide +kernel

private def box22706_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram13_run0 0 0 4 5 (101165299514227) true).map Grid.toRows)
private def box22706_2_gram13_right : Option (Grid 12) := box22706_2_gram13_rightRows.map Grid.ofRows
private theorem box22706_2_gram13_right_eq : splitChild? row22706Orientation.signs box22706_2_gram13_run0 0 0 4 5 (101165299514227) true = box22706_2_gram13_right := by decide +kernel

private def box22706_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram13_left.bind (run row22706Orientation.signs 32 0x21b8b187b296b1a5b7a4b5a4b574b781b9a0b4a0b460b4a5b583b083b5a2b3a2b1a2b062b132806192a0a94086bab2a661a56154a253b3a2a8328271a051a341a640654061a571a4a754a154a054435140516540))).map Grid.toRows)
private def box22706_2_gram14_run0 : Option (Grid 12) := box22706_2_gram14_run0Rows.map Grid.ofRows
private theorem box22706_2_gram14_run0_eq : (box22706_2_gram13_left.bind (run row22706Orientation.signs 32 0x21b8b187b296b1a5b7a4b5a4b574b781b9a0b4a0b460b4a5b583b083b5a2b3a2b1a2b062b132806192a0a94086bab2a661a56154a253b3a2a8328271a051a341a640654061a571a4a754a154a054435140516540)) = box22706_2_gram14_run0 := by decide +kernel

private def box22706_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram14_run0.bind (run row22706Orientation.signs 10 0x21b8b187b296b1a5b7a4b5a4b574b781b9a0b4a0))).map Grid.toRows)
private def box22706_2_gram14_run32 : Option (Grid 12) := box22706_2_gram14_run32Rows.map Grid.ofRows
private theorem box22706_2_gram14_run32_eq : (box22706_2_gram14_run0.bind (run row22706Orientation.signs 10 0x21b8b187b296b1a5b7a4b5a4b574b781b9a0b4a0)) = box22706_2_gram14_run32 := by decide +kernel

private theorem box22706_2_gram14_run : box22706_2_gram13_left.bind (run row22706Orientation.signs 42 0x21b8b187b296b1a5b7a4b5a4b574b781b9a0b4a0b460b4a5b583b083b5a2b3a2b1a2b062b132806192a0a94086bab2a661a56154a253b3a2a8328271a051a341a640654061a571a4a754a154a054435140516540) = box22706_2_gram14_run32 :=
  run_from_eq row22706Orientation.signs 32 10 0x21b8b187b296b1a5b7a4b5a4b574b781b9a0b4a0b460b4a5b583b083b5a2b3a2b1a2b062b132806192a0a94086bab2a661a56154a253b3a2a8328271a051a341a640654061a571a4a754a154a054435140516540 box22706_2_gram14_run0_eq (box22706_2_gram14_run32_eq)

def box22706_2_gram14 : Tree 12 := .close 42 0x21b8b187b296b1a5b7a4b5a4b574b781b9a0b4a0b460b4a5b583b083b5a2b3a2b1a2b062b132806192a0a94086bab2a661a56154a253b3a2a8328271a051a341a640654061a571a4a754a154a054435140516540
private theorem box22706_2_gram14_checked : box22706_2_gram14.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram14_run (by decide +kernel)

private def box22706_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram13_right.bind (run row22706Orientation.signs 32 0xb264b2a3a2534253a3b2a352b4a042a0b460a2b6b296b283b083b043b3a28072b9a092a0b460a940a640a2b6b2a670a4b283b083a253b043b3a280728271a351a051a64071a470a4a754a154a05443514051))).map Grid.toRows)
private def box22706_2_gram15_run0 : Option (Grid 12) := box22706_2_gram15_run0Rows.map Grid.ofRows
private theorem box22706_2_gram15_run0_eq : (box22706_2_gram13_right.bind (run row22706Orientation.signs 32 0xb264b2a3a2534253a3b2a352b4a042a0b460a2b6b296b283b083b043b3a28072b9a092a0b460a940a640a2b6b2a670a4b283b083a253b043b3a280728271a351a051a64071a470a4a754a154a05443514051)) = box22706_2_gram15_run0 := by decide +kernel

private def box22706_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram15_run0.bind (run row22706Orientation.signs 9 0xb264b2a3a2534253a3b2a352b4a042a0b460))).map Grid.toRows)
private def box22706_2_gram15_run32 : Option (Grid 12) := box22706_2_gram15_run32Rows.map Grid.ofRows
private theorem box22706_2_gram15_run32_eq : (box22706_2_gram15_run0.bind (run row22706Orientation.signs 9 0xb264b2a3a2534253a3b2a352b4a042a0b460)) = box22706_2_gram15_run32 := by decide +kernel

private theorem box22706_2_gram15_run : box22706_2_gram13_right.bind (run row22706Orientation.signs 41 0xb264b2a3a2534253a3b2a352b4a042a0b460a2b6b296b283b083b043b3a28072b9a092a0b460a940a640a2b6b2a670a4b283b083a253b043b3a280728271a351a051a64071a470a4a754a154a05443514051) = box22706_2_gram15_run32 :=
  run_from_eq row22706Orientation.signs 32 9 0xb264b2a3a2534253a3b2a352b4a042a0b460a2b6b296b283b083b043b3a28072b9a092a0b460a940a640a2b6b2a670a4b283b083a253b043b3a280728271a351a051a64071a470a4a754a154a05443514051 box22706_2_gram15_run0_eq (box22706_2_gram15_run32_eq)

def box22706_2_gram15 : Tree 12 := .close 41 0xb264b2a3a2534253a3b2a352b4a042a0b460a2b6b296b283b083b043b3a28072b9a092a0b460a940a640a2b6b2a670a4b283b083a253b043b3a280728271a351a051a64071a470a4a754a154a05443514051
private theorem box22706_2_gram15_checked : box22706_2_gram15.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box22706_2_gram15_run (by decide +kernel)

def box22706_2_gram13 : Tree 12 := .split 15 0x3210b2a6a253215332102153a64032102153a351a0514051a32121505310 4 5 (101165299514227) box22706_2_gram14 box22706_2_gram15
private theorem box22706_2_gram13_checked : box22706_2_gram13.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram13_run box22706_2_gram13_left_eq box22706_2_gram13_right_eq box22706_2_gram14_checked box22706_2_gram15_checked

def box22706_2_gram11 : Tree 12 := .split 5 0xa751a3416490a1544051 0 5 (183316780378975) box22706_2_gram12 box22706_2_gram13
private theorem box22706_2_gram11_checked : box22706_2_gram11.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram11_run box22706_2_gram11_left_eq box22706_2_gram11_right_eq box22706_2_gram12_checked box22706_2_gram13_checked

def box22706_2_gram5 : Tree 12 := .split 1 0x3210 4 5 (89639644920329) box22706_2_gram6 box22706_2_gram11
private theorem box22706_2_gram5_checked : box22706_2_gram5.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram5_run box22706_2_gram5_left_eq box22706_2_gram5_right_eq box22706_2_gram6_checked box22706_2_gram11_checked

def box22706_2_gram3 : Tree 12 := .split 2 0xa251a154 0 5 (161737369898638) box22706_2_gram4 box22706_2_gram5
private theorem box22706_2_gram3_checked : box22706_2_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram3_run box22706_2_gram3_left_eq box22706_2_gram3_right_eq box22706_2_gram4_checked box22706_2_gram5_checked

def box22706_2_gram1 : Tree 12 := .split 8 0x50212130321021532130321021533210 4 5 (66588335732533) box22706_2_gram2 box22706_2_gram3
theorem box22706_2_gram1_checked : box22706_2_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_2_gram1_run box22706_2_gram1_left_eq box22706_2_gram1_right_eq box22706_2_gram2_checked box22706_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
