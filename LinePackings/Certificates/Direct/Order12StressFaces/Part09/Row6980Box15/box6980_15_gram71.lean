module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.Bounds

/-! # Gram checks for row 6980 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram33_right.bind (run row6980Orientation.signs 8 0xa174b06274305486b286547184316431403165218270))).map Grid.toRows)
private def box6980_15_gram71_run0 : Option (Grid 12) := box6980_15_gram71_run0Rows.map Grid.ofRows
private theorem box6980_15_gram71_run0_eq : (box6980_15_gram33_right.bind (run row6980Orientation.signs 8 0xa174b06274305486b286547184316431403165218270)) = box6980_15_gram71_run0 := by decide +kernel

private def box6980_15_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram71_run0.bind (run row6980Orientation.signs 3 0xa174b0627430))).map Grid.toRows)
private def box6980_15_gram71_run8 : Option (Grid 12) := box6980_15_gram71_run8Rows.map Grid.ofRows
private theorem box6980_15_gram71_run8_eq : (box6980_15_gram71_run0.bind (run row6980Orientation.signs 3 0xa174b0627430)) = box6980_15_gram71_run8 := by decide +kernel

private theorem box6980_15_gram71_run : box6980_15_gram33_right.bind (run row6980Orientation.signs 11 0xa174b06274305486b286547184316431403165218270) = box6980_15_gram71_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0xa174b06274305486b286547184316431403165218270 box6980_15_gram71_run0_eq (box6980_15_gram71_run8_eq)

private def box6980_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram71_run8 0 0 3 5 (-99978852665146) false).map Grid.toRows)
private def box6980_15_gram71_left : Option (Grid 12) := box6980_15_gram71_leftRows.map Grid.ofRows
private theorem box6980_15_gram71_left_eq : splitChild? row6980Orientation.signs box6980_15_gram71_run8 0 0 3 5 (-99978852665146) false = box6980_15_gram71_left := by decide +kernel

private def box6980_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram71_run8 0 0 3 5 (-99978852665146) true).map Grid.toRows)
private def box6980_15_gram71_right : Option (Grid 12) := box6980_15_gram71_rightRows.map Grid.ofRows
private theorem box6980_15_gram71_right_eq : splitChild? row6980Orientation.signs box6980_15_gram71_run8 0 0 3 5 (-99978852665146) true = box6980_15_gram71_right := by decide +kernel

private def box6980_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram71_left.bind (run row6980Orientation.signs 8 0x94b6b496b476968596546473547353617651745164514351653154317163516376536153))).map Grid.toRows)
private def box6980_15_gram72_run0 : Option (Grid 12) := box6980_15_gram72_run0Rows.map Grid.ofRows
private theorem box6980_15_gram72_run0_eq : (box6980_15_gram71_left.bind (run row6980Orientation.signs 8 0x94b6b496b476968596546473547353617651745164514351653154317163516376536153)) = box6980_15_gram72_run0 := by decide +kernel

private def box6980_15_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram72_run0.bind (run row6980Orientation.signs 8 0x94b6b496b4769685965464735473536176517451))).map Grid.toRows)
private def box6980_15_gram72_run8 : Option (Grid 12) := box6980_15_gram72_run8Rows.map Grid.ofRows
private theorem box6980_15_gram72_run8_eq : (box6980_15_gram72_run0.bind (run row6980Orientation.signs 8 0x94b6b496b4769685965464735473536176517451)) = box6980_15_gram72_run8 := by decide +kernel

private def box6980_15_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram72_run8.bind (run row6980Orientation.signs 2 0x94b6b496))).map Grid.toRows)
private def box6980_15_gram72_run16 : Option (Grid 12) := box6980_15_gram72_run16Rows.map Grid.ofRows
private theorem box6980_15_gram72_run16_eq : (box6980_15_gram72_run8.bind (run row6980Orientation.signs 2 0x94b6b496)) = box6980_15_gram72_run16 := by decide +kernel

private theorem box6980_15_gram72_run : box6980_15_gram71_left.bind (run row6980Orientation.signs 18 0x94b6b496b476968596546473547353617651745164514351653154317163516376536153) = box6980_15_gram72_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x94b6b496b476968596546473547353617651745164514351653154317163516376536153 box6980_15_gram72_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x94b6b496b4769685965464735473536176517451 box6980_15_gram72_run8_eq (box6980_15_gram72_run16_eq))

def box6980_15_gram72 : Tree 12 := .close 18 0x94b6b496b476968596546473547353617651745164514351653154317163516376536153
private theorem box6980_15_gram72_checked : box6980_15_gram72.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram72_run (by decide +kernel)

private def box6980_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram71_right.bind (run row6980Orientation.signs 8 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251843140316521b470437021707430b286a5748673547370637653815361535431))).map Grid.toRows)
private def box6980_15_gram73_run0 : Option (Grid 12) := box6980_15_gram73_run0Rows.map Grid.ofRows
private theorem box6980_15_gram73_run0_eq : (box6980_15_gram71_right.bind (run row6980Orientation.signs 8 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251843140316521b470437021707430b286a5748673547370637653815361535431)) = box6980_15_gram73_run0 := by decide +kernel

private def box6980_15_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram73_run0.bind (run row6980Orientation.signs 8 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251843140316521b470437021707430b286))).map Grid.toRows)
private def box6980_15_gram73_run8 : Option (Grid 12) := box6980_15_gram73_run8Rows.map Grid.ofRows
private theorem box6980_15_gram73_run8_eq : (box6980_15_gram73_run0.bind (run row6980Orientation.signs 8 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251843140316521b470437021707430b286)) = box6980_15_gram73_run8 := by decide +kernel

private def box6980_15_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram73_run8.bind (run row6980Orientation.signs 8 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251))).map Grid.toRows)
private def box6980_15_gram73_run16 : Option (Grid 12) := box6980_15_gram73_run16Rows.map Grid.ofRows
private theorem box6980_15_gram73_run16_eq : (box6980_15_gram73_run8.bind (run row6980Orientation.signs 8 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251)) = box6980_15_gram73_run16 := by decide +kernel

private def box6980_15_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram73_run16.bind (run row6980Orientation.signs 8 0x86b996545461654164bab476968554739543a65164516521b47043702170))).map Grid.toRows)
private def box6980_15_gram73_run24 : Option (Grid 12) := box6980_15_gram73_run24Rows.map Grid.ofRows
private theorem box6980_15_gram73_run24_eq : (box6980_15_gram73_run16.bind (run row6980Orientation.signs 8 0x86b996545461654164bab476968554739543a65164516521b47043702170)) = box6980_15_gram73_run24 := by decide +kernel

private def box6980_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram73_run24.bind (run row6980Orientation.signs 7 0x86b996545461654164bab4769685))).map Grid.toRows)
private def box6980_15_gram73_run32 : Option (Grid 12) := box6980_15_gram73_run32Rows.map Grid.ofRows
private theorem box6980_15_gram73_run32_eq : (box6980_15_gram73_run24.bind (run row6980Orientation.signs 7 0x86b996545461654164bab4769685)) = box6980_15_gram73_run32 := by decide +kernel

private theorem box6980_15_gram73_run : box6980_15_gram71_right.bind (run row6980Orientation.signs 39 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251843140316521b470437021707430b286a5748673547370637653815361535431) = box6980_15_gram73_run32 :=
  run_from_eq row6980Orientation.signs 8 31 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251843140316521b470437021707430b286a5748673547370637653815361535431 box6980_15_gram73_run0_eq (run_from_eq row6980Orientation.signs 8 23 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251843140316521b470437021707430b286 box6980_15_gram73_run8_eq (run_from_eq row6980Orientation.signs 8 15 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251 box6980_15_gram73_run16_eq (run_from_eq row6980Orientation.signs 8 7 0x86b996545461654164bab476968554739543a65164516521b47043702170 box6980_15_gram73_run24_eq (box6980_15_gram73_run32_eq))))

def box6980_15_gram73 : Tree 12 := .close 39 0x86b996545461654164bab476968554739543a65164516521b4704370217064ba9384a574a1745473b062a6517251843140316521b470437021707430b286a5748673547370637653815361535431
private theorem box6980_15_gram73_checked : box6980_15_gram73.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram73_run (by decide +kernel)

def box6980_15_gram71 : Tree 12 := .split 11 0xa174b06274305486b286547184316431403165218270 3 5 (-99978852665146) box6980_15_gram72 box6980_15_gram73
theorem box6980_15_gram71_checked : box6980_15_gram71.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram71_run box6980_15_gram71_left_eq box6980_15_gram71_right_eq box6980_15_gram72_checked box6980_15_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
