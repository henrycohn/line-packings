module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.Bounds

/-! # Gram checks for row 30336 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram8_left.bind (run row30336Orientation.signs 12 0x75b491b471b4ba94a174b971b471648771b491a471a4a974))).map Grid.toRows)
private def box30336_15_gram9_run0 : Option (Grid 12) := box30336_15_gram9_run0Rows.map Grid.ofRows
private theorem box30336_15_gram9_run0_eq : (box30336_15_gram8_left.bind (run row30336Orientation.signs 12 0x75b491b471b4ba94a174b971b471648771b491a471a4a974)) = box30336_15_gram9_run0 := by decide +kernel

private theorem box30336_15_gram9_run : box30336_15_gram8_left.bind (run row30336Orientation.signs 12 0x75b491b471b4ba94a174b971b471648771b491a471a4a974) = box30336_15_gram9_run0 :=
  box30336_15_gram9_run0_eq

private def box30336_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram9_run0 0 0 7 8 (93977199178329) false).map Grid.toRows)
private def box30336_15_gram9_left : Option (Grid 12) := box30336_15_gram9_leftRows.map Grid.ofRows
private theorem box30336_15_gram9_left_eq : splitChild? row30336Orientation.signs box30336_15_gram9_run0 0 0 7 8 (93977199178329) false = box30336_15_gram9_left := by decide +kernel

private def box30336_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram9_run0 0 0 7 8 (93977199178329) true).map Grid.toRows)
private def box30336_15_gram9_right : Option (Grid 12) := box30336_15_gram9_rightRows.map Grid.ofRows
private theorem box30336_15_gram9_right_eq : splitChild? row30336Orientation.signs box30336_15_gram9_run0 0 0 7 8 (93977199178329) true = box30336_15_gram9_right := by decide +kernel

private def box30336_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram9_left.bind (run row30336Orientation.signs 2 0x75b45471))).map Grid.toRows)
private def box30336_15_gram10_run0 : Option (Grid 12) := box30336_15_gram10_run0Rows.map Grid.ofRows
private theorem box30336_15_gram10_run0_eq : (box30336_15_gram9_left.bind (run row30336Orientation.signs 2 0x75b45471)) = box30336_15_gram10_run0 := by decide +kernel

private theorem box30336_15_gram10_run : box30336_15_gram9_left.bind (run row30336Orientation.signs 2 0x75b45471) = box30336_15_gram10_run0 :=
  box30336_15_gram10_run0_eq

private def box30336_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram10_run0 0 0 4 7 (-104660670382451) false).map Grid.toRows)
private def box30336_15_gram10_left : Option (Grid 12) := box30336_15_gram10_leftRows.map Grid.ofRows
private theorem box30336_15_gram10_left_eq : splitChild? row30336Orientation.signs box30336_15_gram10_run0 0 0 4 7 (-104660670382451) false = box30336_15_gram10_left := by decide +kernel

private def box30336_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram10_run0 0 0 4 7 (-104660670382451) true).map Grid.toRows)
private def box30336_15_gram10_right : Option (Grid 12) := box30336_15_gram10_rightRows.map Grid.ofRows
private theorem box30336_15_gram10_right_eq : splitChild? row30336Orientation.signs box30336_15_gram10_run0 0 0 4 7 (-104660670382451) true = box30336_15_gram10_right := by decide +kernel

private def box30336_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram10_left.bind (run row30336Orientation.signs 12 0x54a774a575b475a454a15471a19775b471b471a4a9745471))).map Grid.toRows)
private def box30336_15_gram11_run0 : Option (Grid 12) := box30336_15_gram11_run0Rows.map Grid.ofRows
private theorem box30336_15_gram11_run0_eq : (box30336_15_gram10_left.bind (run row30336Orientation.signs 12 0x54a774a575b475a454a15471a19775b471b471a4a9745471)) = box30336_15_gram11_run0 := by decide +kernel

private theorem box30336_15_gram11_run : box30336_15_gram10_left.bind (run row30336Orientation.signs 12 0x54a774a575b475a454a15471a19775b471b471a4a9745471) = box30336_15_gram11_run0 :=
  box30336_15_gram11_run0_eq

def box30336_15_gram11 : Tree 12 := .close 12 0x54a774a575b475a454a15471a19775b471b471a4a9745471
private theorem box30336_15_gram11_checked : box30336_15_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram11_run (by decide +kernel)

private def box30336_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram10_right.bind (run row30336Orientation.signs 17 0x81b7a17475b491b471b4ba74b17454a1b471547182a6b1a591a471a4a694ba74a974))).map Grid.toRows)
private def box30336_15_gram12_run0 : Option (Grid 12) := box30336_15_gram12_run0Rows.map Grid.ofRows
private theorem box30336_15_gram12_run0_eq : (box30336_15_gram10_right.bind (run row30336Orientation.signs 17 0x81b7a17475b491b471b4ba74b17454a1b471547182a6b1a591a471a4a694ba74a974)) = box30336_15_gram12_run0 := by decide +kernel

private theorem box30336_15_gram12_run : box30336_15_gram10_right.bind (run row30336Orientation.signs 17 0x81b7a17475b491b471b4ba74b17454a1b471547182a6b1a591a471a4a694ba74a974) = box30336_15_gram12_run0 :=
  box30336_15_gram12_run0_eq

private def box30336_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram12_run0 0 0 7 8 (83293727974208) false).map Grid.toRows)
private def box30336_15_gram12_left : Option (Grid 12) := box30336_15_gram12_leftRows.map Grid.ofRows
private theorem box30336_15_gram12_left_eq : splitChild? row30336Orientation.signs box30336_15_gram12_run0 0 0 7 8 (83293727974208) false = box30336_15_gram12_left := by decide +kernel

private def box30336_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram12_run0 0 0 7 8 (83293727974208) true).map Grid.toRows)
private def box30336_15_gram12_right : Option (Grid 12) := box30336_15_gram12_rightRows.map Grid.ofRows
private theorem box30336_15_gram12_right_eq : splitChild? row30336Orientation.signs box30336_15_gram12_run0 0 0 7 8 (83293727974208) true = box30336_15_gram12_right := by decide +kernel

private def box30336_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram12_left.bind (run row30336Orientation.signs 32 0x21a5a2632130321063a832a882962196928682a36172a6327691729172512130321063a892a872a832a8219831b782969286b1a575b4618492a382a35471321032a821a8a3b793b781b731b7b9a7ba87a687b387938782a675b4a8949874817498715471))).map Grid.toRows)
private def box30336_15_gram13_run0 : Option (Grid 12) := box30336_15_gram13_run0Rows.map Grid.ofRows
private theorem box30336_15_gram13_run0_eq : (box30336_15_gram12_left.bind (run row30336Orientation.signs 32 0x21a5a2632130321063a832a882962196928682a36172a6327691729172512130321063a892a872a832a8219831b782969286b1a575b4618492a382a35471321032a821a8a3b793b781b731b7b9a7ba87a687b387938782a675b4a8949874817498715471)) = box30336_15_gram13_run0 := by decide +kernel

private def box30336_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram13_run0.bind (run row30336Orientation.signs 18 0x21a5a2632130321063a832a882962196928682a36172a6327691729172512130321063a8))).map Grid.toRows)
private def box30336_15_gram13_run32 : Option (Grid 12) := box30336_15_gram13_run32Rows.map Grid.ofRows
private theorem box30336_15_gram13_run32_eq : (box30336_15_gram13_run0.bind (run row30336Orientation.signs 18 0x21a5a2632130321063a832a882962196928682a36172a6327691729172512130321063a8)) = box30336_15_gram13_run32 := by decide +kernel

private theorem box30336_15_gram13_run : box30336_15_gram12_left.bind (run row30336Orientation.signs 50 0x21a5a2632130321063a832a882962196928682a36172a6327691729172512130321063a892a872a832a8219831b782969286b1a575b4618492a382a35471321032a821a8a3b793b781b731b7b9a7ba87a687b387938782a675b4a8949874817498715471) = box30336_15_gram13_run32 :=
  run_from_eq row30336Orientation.signs 32 18 0x21a5a2632130321063a832a882962196928682a36172a6327691729172512130321063a892a872a832a8219831b782969286b1a575b4618492a382a35471321032a821a8a3b793b781b731b7b9a7ba87a687b387938782a675b4a8949874817498715471 box30336_15_gram13_run0_eq (box30336_15_gram13_run32_eq)

def box30336_15_gram13 : Tree 12 := .close 50 0x21a5a2632130321063a832a882962196928682a36172a6327691729172512130321063a892a872a832a8219831b782969286b1a575b4618492a382a35471321032a821a8a3b793b781b731b7b9a7ba87a687b387938782a675b4a8949874817498715471
private theorem box30336_15_gram13_checked : box30336_15_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram13_run (by decide +kernel)

private def box30336_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram12_right.bind (run row30336Orientation.signs 32 0x21a5a2632130321032a6217672837263a632321063b831b7b6a782a672a62176b1a5728575a4a694b691769172a885b7a3b7b9a754a7ba87a6876487b387618775b475a4618481745471))).map Grid.toRows)
private def box30336_15_gram14_run0 : Option (Grid 12) := box30336_15_gram14_run0Rows.map Grid.ofRows
private theorem box30336_15_gram14_run0_eq : (box30336_15_gram12_right.bind (run row30336Orientation.signs 32 0x21a5a2632130321032a6217672837263a632321063b831b7b6a782a672a62176b1a5728575a4a694b691769172a885b7a3b7b9a754a7ba87a6876487b387618775b475a4618481745471)) = box30336_15_gram14_run0 := by decide +kernel

private def box30336_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram14_run0.bind (run row30336Orientation.signs 5 0x21a5a2632130321032a6))).map Grid.toRows)
private def box30336_15_gram14_run32 : Option (Grid 12) := box30336_15_gram14_run32Rows.map Grid.ofRows
private theorem box30336_15_gram14_run32_eq : (box30336_15_gram14_run0.bind (run row30336Orientation.signs 5 0x21a5a2632130321032a6)) = box30336_15_gram14_run32 := by decide +kernel

private theorem box30336_15_gram14_run : box30336_15_gram12_right.bind (run row30336Orientation.signs 37 0x21a5a2632130321032a6217672837263a632321063b831b7b6a782a672a62176b1a5728575a4a694b691769172a885b7a3b7b9a754a7ba87a6876487b387618775b475a4618481745471) = box30336_15_gram14_run32 :=
  run_from_eq row30336Orientation.signs 32 5 0x21a5a2632130321032a6217672837263a632321063b831b7b6a782a672a62176b1a5728575a4a694b691769172a885b7a3b7b9a754a7ba87a6876487b387618775b475a4618481745471 box30336_15_gram14_run0_eq (box30336_15_gram14_run32_eq)

def box30336_15_gram14 : Tree 12 := .close 37 0x21a5a2632130321032a6217672837263a632321063b831b7b6a782a672a62176b1a5728575a4a694b691769172a885b7a3b7b9a754a7ba87a6876487b387618775b475a4618481745471
private theorem box30336_15_gram14_checked : box30336_15_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box30336_15_gram14_run (by decide +kernel)

def box30336_15_gram12 : Tree 12 := .split 17 0x81b7a17475b491b471b4ba74b17454a1b471547182a6b1a591a471a4a694ba74a974 7 8 (83293727974208) box30336_15_gram13 box30336_15_gram14
private theorem box30336_15_gram12_checked : box30336_15_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram12_run box30336_15_gram12_left_eq box30336_15_gram12_right_eq box30336_15_gram13_checked box30336_15_gram14_checked

def box30336_15_gram10 : Tree 12 := .split 2 0x75b45471 4 7 (-104660670382451) box30336_15_gram11 box30336_15_gram12
private theorem box30336_15_gram10_checked : box30336_15_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box30336_15_gram10_run box30336_15_gram10_left_eq box30336_15_gram10_right_eq box30336_15_gram11_checked box30336_15_gram12_checked

private def box30336_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram9_right.bind (run row30336Orientation.signs 32 0x3120321031b7b387328782a672a621a57283a2638732a632321063b8a3b7217672837263b691b6712130321063b831b7b9a782a672a6a8762176b1a5ba74b6917691b471b1a5a694618472a881b7ba87a6876487b3878174))).map Grid.toRows)
private def box30336_15_gram15_run0 : Option (Grid 12) := box30336_15_gram15_run0Rows.map Grid.ofRows
private theorem box30336_15_gram15_run0_eq : (box30336_15_gram9_right.bind (run row30336Orientation.signs 32 0x3120321031b7b387328782a672a621a57283a2638732a632321063b8a3b7217672837263b691b6712130321063b831b7b9a782a672a6a8762176b1a5ba74b6917691b471b1a5a694618472a881b7ba87a6876487b3878174)) = box30336_15_gram15_run0 := by decide +kernel

private def box30336_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram15_run0.bind (run row30336Orientation.signs 12 0x3120321031b7b387328782a672a621a57283a2638732a632))).map Grid.toRows)
private def box30336_15_gram15_run32 : Option (Grid 12) := box30336_15_gram15_run32Rows.map Grid.ofRows
private theorem box30336_15_gram15_run32_eq : (box30336_15_gram15_run0.bind (run row30336Orientation.signs 12 0x3120321031b7b387328782a672a621a57283a2638732a632)) = box30336_15_gram15_run32 := by decide +kernel

private theorem box30336_15_gram15_run : box30336_15_gram9_right.bind (run row30336Orientation.signs 44 0x3120321031b7b387328782a672a621a57283a2638732a632321063b8a3b7217672837263b691b6712130321063b831b7b9a782a672a6a8762176b1a5ba74b6917691b471b1a5a694618472a881b7ba87a6876487b3878174) = box30336_15_gram15_run32 :=
  run_from_eq row30336Orientation.signs 32 12 0x3120321031b7b387328782a672a621a57283a2638732a632321063b8a3b7217672837263b691b6712130321063b831b7b9a782a672a6a8762176b1a5ba74b6917691b471b1a5a694618472a881b7ba87a6876487b3878174 box30336_15_gram15_run0_eq (box30336_15_gram15_run32_eq)

def box30336_15_gram15 : Tree 12 := .close 44 0x3120321031b7b387328782a672a621a57283a2638732a632321063b8a3b7217672837263b691b6712130321063b831b7b9a782a672a6a8762176b1a5ba74b6917691b471b1a5a694618472a881b7ba87a6876487b3878174
private theorem box30336_15_gram15_checked : box30336_15_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box30336_15_gram15_run (by decide +kernel)

def box30336_15_gram9 : Tree 12 := .split 12 0x75b491b471b4ba94a174b971b471648771b491a471a4a974 7 8 (93977199178329) box30336_15_gram10 box30336_15_gram15
theorem box30336_15_gram9_checked : box30336_15_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box30336_15_gram9_run box30336_15_gram9_left_eq box30336_15_gram9_right_eq box30336_15_gram10_checked box30336_15_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
