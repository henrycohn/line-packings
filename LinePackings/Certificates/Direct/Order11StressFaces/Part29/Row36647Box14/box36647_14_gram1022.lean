module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram998_right.bind (run row36647Orientation.signs 1 0x9864))).map Grid.toRows)
private def box36647_14_gram1022_run0 : Option (Grid 11) := box36647_14_gram1022_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1022_run0_eq : (box36647_14_gram998_right.bind (run row36647Orientation.signs 1 0x9864)) = box36647_14_gram1022_run0 := by decide +kernel

private theorem box36647_14_gram1022_run : box36647_14_gram998_right.bind (run row36647Orientation.signs 1 0x9864) = box36647_14_gram1022_run0 :=
  box36647_14_gram1022_run0_eq

private def box36647_14_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1022_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram1022_left : Option (Grid 11) := box36647_14_gram1022_leftRows.map Grid.ofRows
private theorem box36647_14_gram1022_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1022_run0 0 0 5 6 (77382656350752) false = box36647_14_gram1022_left := by decide +kernel

private def box36647_14_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1022_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram1022_right : Option (Grid 11) := box36647_14_gram1022_rightRows.map Grid.ofRows
private theorem box36647_14_gram1022_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1022_run0 0 0 5 6 (77382656350752) true = box36647_14_gram1022_right := by decide +kernel

private def box36647_14_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1022_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_14_gram1023_run0 : Option (Grid 11) := box36647_14_gram1023_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1023_run0_eq : (box36647_14_gram1022_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_14_gram1023_run0 := by decide +kernel

private theorem box36647_14_gram1023_run : box36647_14_gram1022_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_14_gram1023_run0 :=
  box36647_14_gram1023_run0_eq

private def box36647_14_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1023_run0 0 0 4 5 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram1023_left : Option (Grid 11) := box36647_14_gram1023_leftRows.map Grid.ofRows
private theorem box36647_14_gram1023_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1023_run0 0 0 4 5 (139024183135517) false = box36647_14_gram1023_left := by decide +kernel

private def box36647_14_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1023_run0 0 0 4 5 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram1023_right : Option (Grid 11) := box36647_14_gram1023_rightRows.map Grid.ofRows
private theorem box36647_14_gram1023_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1023_run0 0 0 4 5 (139024183135517) true = box36647_14_gram1023_right := by decide +kernel

private def box36647_14_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1023_left.bind (run row36647Orientation.signs 8 0x6154615242512154425121a642656194915442a6a4659564))).map Grid.toRows)
private def box36647_14_gram1024_run0 : Option (Grid 11) := box36647_14_gram1024_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1024_run0_eq : (box36647_14_gram1023_left.bind (run row36647Orientation.signs 8 0x6154615242512154425121a642656194915442a6a4659564)) = box36647_14_gram1024_run0 := by decide +kernel

private def box36647_14_gram1024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1024_run0.bind (run row36647Orientation.signs 4 0x6154615242512154))).map Grid.toRows)
private def box36647_14_gram1024_run8 : Option (Grid 11) := box36647_14_gram1024_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1024_run8_eq : (box36647_14_gram1024_run0.bind (run row36647Orientation.signs 4 0x6154615242512154)) = box36647_14_gram1024_run8 := by decide +kernel

private theorem box36647_14_gram1024_run : box36647_14_gram1023_left.bind (run row36647Orientation.signs 12 0x6154615242512154425121a642656194915442a6a4659564) = box36647_14_gram1024_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6154615242512154425121a642656194915442a6a4659564 box36647_14_gram1024_run0_eq (box36647_14_gram1024_run8_eq)

private def box36647_14_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1024_run8 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram1024_left : Option (Grid 11) := box36647_14_gram1024_leftRows.map Grid.ofRows
private theorem box36647_14_gram1024_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1024_run8 0 0 5 6 (65054350993799) false = box36647_14_gram1024_left := by decide +kernel

private def box36647_14_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1024_run8 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram1024_right : Option (Grid 11) := box36647_14_gram1024_rightRows.map Grid.ofRows
private theorem box36647_14_gram1024_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1024_run8 0 0 5 6 (65054350993799) true = box36647_14_gram1024_right := by decide +kernel

private def box36647_14_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1024_left.bind (run row36647Orientation.signs 2 0x65426451))).map Grid.toRows)
private def box36647_14_gram1025_run0 : Option (Grid 11) := box36647_14_gram1025_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1025_run0_eq : (box36647_14_gram1024_left.bind (run row36647Orientation.signs 2 0x65426451)) = box36647_14_gram1025_run0 := by decide +kernel

private theorem box36647_14_gram1025_run : box36647_14_gram1024_left.bind (run row36647Orientation.signs 2 0x65426451) = box36647_14_gram1025_run0 :=
  box36647_14_gram1025_run0_eq

def box36647_14_gram1025 : Tree 11 := .close 2 0x65426451
private theorem box36647_14_gram1025_checked : box36647_14_gram1025.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1024_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1025_run (by decide +kernel)

private def box36647_14_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1024_right.bind (run row36647Orientation.signs 4 0x5164615461526451))).map Grid.toRows)
private def box36647_14_gram1026_run0 : Option (Grid 11) := box36647_14_gram1026_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1026_run0_eq : (box36647_14_gram1024_right.bind (run row36647Orientation.signs 4 0x5164615461526451)) = box36647_14_gram1026_run0 := by decide +kernel

private theorem box36647_14_gram1026_run : box36647_14_gram1024_right.bind (run row36647Orientation.signs 4 0x5164615461526451) = box36647_14_gram1026_run0 :=
  box36647_14_gram1026_run0_eq

def box36647_14_gram1026 : Tree 11 := .close 4 0x5164615461526451
private theorem box36647_14_gram1026_checked : box36647_14_gram1026.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1024_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1026_run (by decide +kernel)

def box36647_14_gram1024 : Tree 11 := .split 12 0x6154615242512154425121a642656194915442a6a4659564 5 6 (65054350993799) box36647_14_gram1025 box36647_14_gram1026
private theorem box36647_14_gram1024_checked : box36647_14_gram1024.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1023_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1024_run box36647_14_gram1024_left_eq box36647_14_gram1024_right_eq box36647_14_gram1025_checked box36647_14_gram1026_checked

private def box36647_14_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1023_right.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a661849154615281a921a992a642a691a47694a96495648654915481547154a4517451))).map Grid.toRows)
private def box36647_14_gram1027_run0 : Option (Grid 11) := box36647_14_gram1027_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1027_run0_eq : (box36647_14_gram1023_right.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a661849154615281a921a992a642a691a47694a96495648654915481547154a4517451)) = box36647_14_gram1027_run0 := by decide +kernel

private def box36647_14_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1027_run0.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a661849154615281a921a992a642a691a47694))).map Grid.toRows)
private def box36647_14_gram1027_run8 : Option (Grid 11) := box36647_14_gram1027_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1027_run8_eq : (box36647_14_gram1027_run0.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a661849154615281a921a992a642a691a47694)) = box36647_14_gram1027_run8 := by decide +kernel

private def box36647_14_gram1027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1027_run8.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a66184))).map Grid.toRows)
private def box36647_14_gram1027_run16 : Option (Grid 11) := box36647_14_gram1027_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1027_run16_eq : (box36647_14_gram1027_run8.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a66184)) = box36647_14_gram1027_run16 := by decide +kernel

private def box36647_14_gram1027_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1027_run16.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154))).map Grid.toRows)
private def box36647_14_gram1027_run24 : Option (Grid 11) := box36647_14_gram1027_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1027_run24_eq : (box36647_14_gram1027_run16.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154)) = box36647_14_gram1027_run24 := by decide +kernel

private def box36647_14_gram1027_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1027_run24.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a96191649154956191549561))).map Grid.toRows)
private def box36647_14_gram1027_run32 : Option (Grid 11) := box36647_14_gram1027_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1027_run32_eq : (box36647_14_gram1027_run24.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a96191649154956191549561)) = box36647_14_gram1027_run32 := by decide +kernel

private def box36647_14_gram1027_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1027_run32.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a7917691))).map Grid.toRows)
private def box36647_14_gram1027_run40 : Option (Grid 11) := box36647_14_gram1027_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1027_run40_eq : (box36647_14_gram1027_run32.bind (run row36647Orientation.signs 8 0x7165704276914051749671655042769142a6a475a7657165a7917691)) = box36647_14_gram1027_run40 := by decide +kernel

private def box36647_14_gram1027_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1027_run40.bind (run row36647Orientation.signs 6 0x716570427691405174967165))).map Grid.toRows)
private def box36647_14_gram1027_run48 : Option (Grid 11) := box36647_14_gram1027_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1027_run48_eq : (box36647_14_gram1027_run40.bind (run row36647Orientation.signs 6 0x716570427691405174967165)) = box36647_14_gram1027_run48 := by decide +kernel

private theorem box36647_14_gram1027_run : box36647_14_gram1023_right.bind (run row36647Orientation.signs 54 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a661849154615281a921a992a642a691a47694a96495648654915481547154a4517451) = box36647_14_gram1027_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a661849154615281a921a992a642a691a47694a96495648654915481547154a4517451 box36647_14_gram1027_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a661849154615281a921a992a642a691a47694 box36647_14_gram1027_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a66184 box36647_14_gram1027_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154 box36647_14_gram1027_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a96191649154956191549561 box36647_14_gram1027_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x7165704276914051749671655042769142a6a475a7657165a7917691 box36647_14_gram1027_run40_eq (box36647_14_gram1027_run48_eq))))))

private def box36647_14_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1027_run48 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram1027_left : Option (Grid 11) := box36647_14_gram1027_leftRows.map Grid.ofRows
private theorem box36647_14_gram1027_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1027_run48 0 0 4 6 (-163680793849423) false = box36647_14_gram1027_left := by decide +kernel

private def box36647_14_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1027_run48 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram1027_right : Option (Grid 11) := box36647_14_gram1027_rightRows.map Grid.ofRows
private theorem box36647_14_gram1027_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1027_run48 0 0 4 6 (-163680793849423) true = box36647_14_gram1027_right := by decide +kernel

private def box36647_14_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1027_left.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251854132403120431081a982a642a6a49671652165916486546154769132703120))).map Grid.toRows)
private def box36647_14_gram1028_run0 : Option (Grid 11) := box36647_14_gram1028_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1028_run0_eq : (box36647_14_gram1027_left.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251854132403120431081a982a642a6a49671652165916486546154769132703120)) = box36647_14_gram1028_run0 := by decide +kernel

private def box36647_14_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1028_run0.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251854132403120431081a982a642a6a496))).map Grid.toRows)
private def box36647_14_gram1028_run8 : Option (Grid 11) := box36647_14_gram1028_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1028_run8_eq : (box36647_14_gram1028_run0.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251854132403120431081a982a642a6a496)) = box36647_14_gram1028_run8 := by decide +kernel

private def box36647_14_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1028_run8.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251))).map Grid.toRows)
private def box36647_14_gram1028_run16 : Option (Grid 11) := box36647_14_gram1028_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1028_run16_eq : (box36647_14_gram1028_run8.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251)) = box36647_14_gram1028_run16 := by decide +kernel

private def box36647_14_gram1028_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1028_run16.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a674968675876571656372317287327691312032107165317287427691))).map Grid.toRows)
private def box36647_14_gram1028_run24 : Option (Grid 11) := box36647_14_gram1028_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1028_run24_eq : (box36647_14_gram1028_run16.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a674968675876571656372317287327691312032107165317287427691)) = box36647_14_gram1028_run24 := by decide +kernel

private def box36647_14_gram1028_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1028_run24.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a6749686758765716563723172))).map Grid.toRows)
private def box36647_14_gram1028_run32 : Option (Grid 11) := box36647_14_gram1028_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1028_run32_eq : (box36647_14_gram1028_run24.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a6749686758765716563723172)) = box36647_14_gram1028_run32 := by decide +kernel

private def box36647_14_gram1028_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1028_run32.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120))).map Grid.toRows)
private def box36647_14_gram1028_run40 : Option (Grid 11) := box36647_14_gram1028_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1028_run40_eq : (box36647_14_gram1028_run32.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120)) = box36647_14_gram1028_run40 := by decide +kernel

private def box36647_14_gram1028_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1028_run40.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765))).map Grid.toRows)
private def box36647_14_gram1028_run48 : Option (Grid 11) := box36647_14_gram1028_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1028_run48_eq : (box36647_14_gram1028_run40.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765)) = box36647_14_gram1028_run48 := by decide +kernel

private def box36647_14_gram1028_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1028_run48.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a8))).map Grid.toRows)
private def box36647_14_gram1028_run56 : Option (Grid 11) := box36647_14_gram1028_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1028_run56_eq : (box36647_14_gram1028_run48.bind (run row36647Orientation.signs 8 0x325454734263748243826372437253413120321063a8)) = box36647_14_gram1028_run56 := by decide +kernel

private def box36647_14_gram1028_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1028_run56.bind (run row36647Orientation.signs 3 0x325454734263))).map Grid.toRows)
private def box36647_14_gram1028_run64 : Option (Grid 11) := box36647_14_gram1028_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1028_run64_eq : (box36647_14_gram1028_run56.bind (run row36647Orientation.signs 3 0x325454734263)) = box36647_14_gram1028_run64 := by decide +kernel

private theorem box36647_14_gram1028_run : box36647_14_gram1027_left.bind (run row36647Orientation.signs 67 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251854132403120431081a982a642a6a49671652165916486546154769132703120) = box36647_14_gram1028_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251854132403120431081a982a642a6a49671652165916486546154769132703120 box36647_14_gram1028_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251854132403120431081a982a642a6a496 box36647_14_gram1028_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251 box36647_14_gram1028_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a674968675876571656372317287327691312032107165317287427691 box36647_14_gram1028_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a6749686758765716563723172 box36647_14_gram1028_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120 box36647_14_gram1028_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765 box36647_14_gram1028_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x325454734263748243826372437253413120321063a8 box36647_14_gram1028_run56_eq (box36647_14_gram1028_run64_eq))))))))

def box36647_14_gram1028 : Tree 11 := .close 67 0x325454734263748243826372437253413120321063a882a642a67496537631768675a475a765638474824382437287327691a3613120321082a67496867587657165637231728732769131203210716531728742769131203210317642657165637276914251854132403120431081a982a642a6a49671652165916486546154769132703120
private theorem box36647_14_gram1028_checked : box36647_14_gram1028.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1027_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1028_run (by decide +kernel)

private def box36647_14_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1027_right.bind (run row36647Orientation.signs 2 0x51646154))).map Grid.toRows)
private def box36647_14_gram1029_run0 : Option (Grid 11) := box36647_14_gram1029_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1029_run0_eq : (box36647_14_gram1027_right.bind (run row36647Orientation.signs 2 0x51646154)) = box36647_14_gram1029_run0 := by decide +kernel

private theorem box36647_14_gram1029_run : box36647_14_gram1027_right.bind (run row36647Orientation.signs 2 0x51646154) = box36647_14_gram1029_run0 :=
  box36647_14_gram1029_run0_eq

def box36647_14_gram1029 : Tree 11 := .close 2 0x51646154
private theorem box36647_14_gram1029_checked : box36647_14_gram1029.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1027_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1029_run (by decide +kernel)

def box36647_14_gram1027 : Tree 11 := .split 54 0x7165704276914051749671655042769142a6a475a7657165a791769171657691a961916491549561915495614251216561546184615281a991a42154a961425121a66184615281a921a661849154615281a921a992a642a691a47694a96495648654915481547154a4517451 4 6 (-163680793849423) box36647_14_gram1028 box36647_14_gram1029
private theorem box36647_14_gram1027_checked : box36647_14_gram1027.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1023_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1027_run box36647_14_gram1027_left_eq box36647_14_gram1027_right_eq box36647_14_gram1028_checked box36647_14_gram1029_checked

def box36647_14_gram1023 : Tree 11 := .split 2 0x61a5a265 4 5 (139024183135517) box36647_14_gram1024 box36647_14_gram1027
private theorem box36647_14_gram1023_checked : box36647_14_gram1023.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1022_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1023_run box36647_14_gram1023_left_eq box36647_14_gram1023_right_eq box36647_14_gram1024_checked box36647_14_gram1027_checked

private def box36647_14_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1022_right.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
private def box36647_14_gram1030_run0 : Option (Grid 11) := box36647_14_gram1030_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1030_run0_eq : (box36647_14_gram1022_right.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_14_gram1030_run0 := by decide +kernel

private theorem box36647_14_gram1030_run : box36647_14_gram1022_right.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_14_gram1030_run0 :=
  box36647_14_gram1030_run0_eq

private def box36647_14_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1030_run0 0 0 4 5 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram1030_left : Option (Grid 11) := box36647_14_gram1030_leftRows.map Grid.ofRows
private theorem box36647_14_gram1030_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1030_run0 0 0 4 5 (139024183135517) false = box36647_14_gram1030_left := by decide +kernel

private def box36647_14_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1030_run0 0 0 4 5 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram1030_right : Option (Grid 11) := box36647_14_gram1030_rightRows.map Grid.ofRows
private theorem box36647_14_gram1030_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1030_run0 0 0 4 5 (139024183135517) true = box36647_14_gram1030_right := by decide +kernel

private def box36647_14_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1030_left.bind (run row36647Orientation.signs 8 0x81a961847154a9617451405181a971659164825461525042a9614251618421546152425181a921a9a96161849154615281a921a99276a9649564865491548154))).map Grid.toRows)
private def box36647_14_gram1031_run0 : Option (Grid 11) := box36647_14_gram1031_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1031_run0_eq : (box36647_14_gram1030_left.bind (run row36647Orientation.signs 8 0x81a961847154a9617451405181a971659164825461525042a9614251618421546152425181a921a9a96161849154615281a921a99276a9649564865491548154)) = box36647_14_gram1031_run0 := by decide +kernel

private def box36647_14_gram1031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1031_run0.bind (run row36647Orientation.signs 8 0x81a961847154a9617451405181a971659164825461525042a9614251618421546152425181a921a9a961618491546152))).map Grid.toRows)
private def box36647_14_gram1031_run8 : Option (Grid 11) := box36647_14_gram1031_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1031_run8_eq : (box36647_14_gram1031_run0.bind (run row36647Orientation.signs 8 0x81a961847154a9617451405181a971659164825461525042a9614251618421546152425181a921a9a961618491546152)) = box36647_14_gram1031_run8 := by decide +kernel

private def box36647_14_gram1031_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1031_run8.bind (run row36647Orientation.signs 8 0x81a961847154a9617451405181a971659164825461525042a961425161842154))).map Grid.toRows)
private def box36647_14_gram1031_run16 : Option (Grid 11) := box36647_14_gram1031_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1031_run16_eq : (box36647_14_gram1031_run8.bind (run row36647Orientation.signs 8 0x81a961847154a9617451405181a971659164825461525042a961425161842154)) = box36647_14_gram1031_run16 := by decide +kernel

private def box36647_14_gram1031_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1031_run16.bind (run row36647Orientation.signs 8 0x81a961847154a9617451405181a97165))).map Grid.toRows)
private def box36647_14_gram1031_run24 : Option (Grid 11) := box36647_14_gram1031_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1031_run24_eq : (box36647_14_gram1031_run16.bind (run row36647Orientation.signs 8 0x81a961847154a9617451405181a97165)) = box36647_14_gram1031_run24 := by decide +kernel

private theorem box36647_14_gram1031_run : box36647_14_gram1030_left.bind (run row36647Orientation.signs 32 0x81a961847154a9617451405181a971659164825461525042a9614251618421546152425181a921a9a96161849154615281a921a99276a9649564865491548154) = box36647_14_gram1031_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x81a961847154a9617451405181a971659164825461525042a9614251618421546152425181a921a9a96161849154615281a921a99276a9649564865491548154 box36647_14_gram1031_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x81a961847154a9617451405181a971659164825461525042a9614251618421546152425181a921a9a961618491546152 box36647_14_gram1031_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x81a961847154a9617451405181a971659164825461525042a961425161842154 box36647_14_gram1031_run16_eq (box36647_14_gram1031_run24_eq)))

private def box36647_14_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1031_run24 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram1031_left : Option (Grid 11) := box36647_14_gram1031_leftRows.map Grid.ofRows
private theorem box36647_14_gram1031_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1031_run24 0 0 4 6 (-163680793849423) false = box36647_14_gram1031_left := by decide +kernel

private def box36647_14_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1031_run24 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram1031_right : Option (Grid 11) := box36647_14_gram1031_rightRows.map Grid.ofRows
private theorem box36647_14_gram1031_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1031_run24 0 0 4 6 (-163680793849423) true = box36647_14_gram1031_right := by decide +kernel

private def box36647_14_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1031_left.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a97496715450427691a9614051749692a491645042769182a642a6a49676946184986491648654))).map Grid.toRows)
private def box36647_14_gram1032_run0 : Option (Grid 11) := box36647_14_gram1032_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1032_run0_eq : (box36647_14_gram1031_left.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a97496715450427691a9614051749692a491645042769182a642a6a49676946184986491648654)) = box36647_14_gram1032_run0 := by decide +kernel

private def box36647_14_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1032_run0.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a97496715450427691a9614051749692a4916450427691))).map Grid.toRows)
private def box36647_14_gram1032_run8 : Option (Grid 11) := box36647_14_gram1032_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1032_run8_eq : (box36647_14_gram1032_run0.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a97496715450427691a9614051749692a4916450427691)) = box36647_14_gram1032_run8 := by decide +kernel

private def box36647_14_gram1032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1032_run8.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a9749671545042))).map Grid.toRows)
private def box36647_14_gram1032_run16 : Option (Grid 11) := box36647_14_gram1032_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1032_run16_eq : (box36647_14_gram1032_run8.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a9749671545042)) = box36647_14_gram1032_run16 := by decide +kernel

private def box36647_14_gram1032_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1032_run16.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042))).map Grid.toRows)
private def box36647_14_gram1032_run24 : Option (Grid 11) := box36647_14_gram1032_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1032_run24_eq : (box36647_14_gram1032_run16.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042)) = box36647_14_gram1032_run24 := by decide +kernel

private def box36647_14_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1032_run24.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042))).map Grid.toRows)
private def box36647_14_gram1032_run32 : Option (Grid 11) := box36647_14_gram1032_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1032_run32_eq : (box36647_14_gram1032_run24.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042)) = box36647_14_gram1032_run32 := by decide +kernel

private def box36647_14_gram1032_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1032_run32.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a765708387428042))).map Grid.toRows)
private def box36647_14_gram1032_run40 : Option (Grid 11) := box36647_14_gram1032_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1032_run40_eq : (box36647_14_gram1032_run32.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a765708387428042)) = box36647_14_gram1032_run40 := by decide +kernel

private def box36647_14_gram1032_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1032_run40.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a785867576949274827374824382437287428732324074924382))).map Grid.toRows)
private def box36647_14_gram1032_run48 : Option (Grid 11) := box36647_14_gram1032_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1032_run48_eq : (box36647_14_gram1032_run40.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a785867576949274827374824382437287428732324074924382)) = box36647_14_gram1032_run48 := by decide +kernel

private def box36647_14_gram1032_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1032_run48.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a7858675769492748273))).map Grid.toRows)
private def box36647_14_gram1032_run56 : Option (Grid 11) := box36647_14_gram1032_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1032_run56_eq : (box36647_14_gram1032_run48.bind (run row36647Orientation.signs 8 0x87428732324082a674964296927672a5a7858675769492748273)) = box36647_14_gram1032_run56 := by decide +kernel

private def box36647_14_gram1032_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1032_run56.bind (run row36647Orientation.signs 5 0x87428732324082a67496))).map Grid.toRows)
private def box36647_14_gram1032_run64 : Option (Grid 11) := box36647_14_gram1032_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1032_run64_eq : (box36647_14_gram1032_run56.bind (run row36647Orientation.signs 5 0x87428732324082a67496)) = box36647_14_gram1032_run64 := by decide +kernel

private theorem box36647_14_gram1032_run : box36647_14_gram1031_left.bind (run row36647Orientation.signs 69 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a97496715450427691a9614051749692a491645042769182a642a6a49676946184986491648654) = box36647_14_gram1032_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a97496715450427691a9614051749692a491645042769182a642a6a49676946184986491648654 box36647_14_gram1032_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a97496715450427691a9614051749692a4916450427691 box36647_14_gram1032_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a9749671545042 box36647_14_gram1032_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042 box36647_14_gram1032_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042 box36647_14_gram1032_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a765708387428042 box36647_14_gram1032_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x87428732324082a674964296927672a5a785867576949274827374824382437287428732324074924382 box36647_14_gram1032_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x87428732324082a674964296927672a5a7858675769492748273 box36647_14_gram1032_run56_eq (box36647_14_gram1032_run64_eq))))))))

def box36647_14_gram1032 : Tree 11 := .close 69 0x87428732324082a674964296927672a5a78586757694927482737482438243728742873232407492438243723270927672a5a76570838742804270427691405172a5a765715474925042769140517496927672a5a76571545042a79176914051854181a97496715450427691a9614051749692a491645042769182a642a6a49676946184986491648654
private theorem box36647_14_gram1032_checked : box36647_14_gram1032.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1031_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1032_run (by decide +kernel)

private def box36647_14_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1031_right.bind (run row36647Orientation.signs 4 0x6542429692a4a462))).map Grid.toRows)
private def box36647_14_gram1033_run0 : Option (Grid 11) := box36647_14_gram1033_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1033_run0_eq : (box36647_14_gram1031_right.bind (run row36647Orientation.signs 4 0x6542429692a4a462)) = box36647_14_gram1033_run0 := by decide +kernel

private theorem box36647_14_gram1033_run : box36647_14_gram1031_right.bind (run row36647Orientation.signs 4 0x6542429692a4a462) = box36647_14_gram1033_run0 :=
  box36647_14_gram1033_run0_eq

def box36647_14_gram1033 : Tree 11 := .close 4 0x6542429692a4a462
private theorem box36647_14_gram1033_checked : box36647_14_gram1033.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1031_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1033_run (by decide +kernel)

def box36647_14_gram1031 : Tree 11 := .split 32 0x81a961847154a9617451405181a971659164825461525042a9614251618421546152425181a921a9a96161849154615281a921a99276a9649564865491548154 4 6 (-163680793849423) box36647_14_gram1032 box36647_14_gram1033
private theorem box36647_14_gram1031_checked : box36647_14_gram1031.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1030_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1031_run box36647_14_gram1031_left_eq box36647_14_gram1031_right_eq box36647_14_gram1032_checked box36647_14_gram1033_checked

private def box36647_14_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1030_right.bind (run row36647Orientation.signs 8 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165769461849164615281a921a66184915481a9a9649564865491548154a4517451))).map Grid.toRows)
private def box36647_14_gram1034_run0 : Option (Grid 11) := box36647_14_gram1034_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1034_run0_eq : (box36647_14_gram1030_right.bind (run row36647Orientation.signs 8 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165769461849164615281a921a66184915481a9a9649564865491548154a4517451)) = box36647_14_gram1034_run0 := by decide +kernel

private def box36647_14_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1034_run0.bind (run row36647Orientation.signs 8 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165769461849164615281a921a661849154))).map Grid.toRows)
private def box36647_14_gram1034_run8 : Option (Grid 11) := box36647_14_gram1034_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1034_run8_eq : (box36647_14_gram1034_run0.bind (run row36647Orientation.signs 8 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165769461849164615281a921a661849154)) = box36647_14_gram1034_run8 := by decide +kernel

private def box36647_14_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1034_run8.bind (run row36647Orientation.signs 8 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165))).map Grid.toRows)
private def box36647_14_gram1034_run16 : Option (Grid 11) := box36647_14_gram1034_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1034_run16_eq : (box36647_14_gram1034_run8.bind (run row36647Orientation.signs 8 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165)) = box36647_14_gram1034_run16 := by decide +kernel

private def box36647_14_gram1034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1034_run16.bind (run row36647Orientation.signs 8 0x72a5a791a9619154715495a682a674967691a961956171547496769140518254715491645042))).map Grid.toRows)
private def box36647_14_gram1034_run24 : Option (Grid 11) := box36647_14_gram1034_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1034_run24_eq : (box36647_14_gram1034_run16.bind (run row36647Orientation.signs 8 0x72a5a791a9619154715495a682a674967691a961956171547496769140518254715491645042)) = box36647_14_gram1034_run24 := by decide +kernel

private def box36647_14_gram1034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1034_run24.bind (run row36647Orientation.signs 8 0x72a5a791a9619154715495a682a674967691a9619561))).map Grid.toRows)
private def box36647_14_gram1034_run32 : Option (Grid 11) := box36647_14_gram1034_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1034_run32_eq : (box36647_14_gram1034_run24.bind (run row36647Orientation.signs 8 0x72a5a791a9619154715495a682a674967691a9619561)) = box36647_14_gram1034_run32 := by decide +kernel

private def box36647_14_gram1034_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1034_run32.bind (run row36647Orientation.signs 3 0x72a5a791a961))).map Grid.toRows)
private def box36647_14_gram1034_run40 : Option (Grid 11) := box36647_14_gram1034_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1034_run40_eq : (box36647_14_gram1034_run32.bind (run row36647Orientation.signs 3 0x72a5a791a961)) = box36647_14_gram1034_run40 := by decide +kernel

private theorem box36647_14_gram1034_run : box36647_14_gram1030_right.bind (run row36647Orientation.signs 43 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165769461849164615281a921a66184915481a9a9649564865491548154a4517451) = box36647_14_gram1034_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165769461849164615281a921a66184915481a9a9649564865491548154a4517451 box36647_14_gram1034_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165769461849164615281a921a661849154 box36647_14_gram1034_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165 box36647_14_gram1034_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x72a5a791a9619154715495a682a674967691a961956171547496769140518254715491645042 box36647_14_gram1034_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x72a5a791a9619154715495a682a674967691a9619561 box36647_14_gram1034_run32_eq (box36647_14_gram1034_run40_eq)))))

private def box36647_14_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1034_run40 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram1034_left : Option (Grid 11) := box36647_14_gram1034_leftRows.map Grid.ofRows
private theorem box36647_14_gram1034_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1034_run40 0 0 4 6 (-163680793849423) false = box36647_14_gram1034_left := by decide +kernel

private def box36647_14_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1034_run40 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram1034_right : Option (Grid 11) := box36647_14_gram1034_rightRows.map Grid.ofRows
private theorem box36647_14_gram1034_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1034_run40 0 0 4 6 (-163680793849423) true = box36647_14_gram1034_right := by decide +kernel

private def box36647_14_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1034_left.bind (run row36647Orientation.signs 8 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a7654382a4528542a7917691a9614251324082a642a6a49621656184916486544372))).map Grid.toRows)
private def box36647_14_gram1035_run0 : Option (Grid 11) := box36647_14_gram1035_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1035_run0_eq : (box36647_14_gram1034_left.bind (run row36647Orientation.signs 8 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a7654382a4528542a7917691a9614251324082a642a6a49621656184916486544372)) = box36647_14_gram1035_run0 := by decide +kernel

private def box36647_14_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1035_run0.bind (run row36647Orientation.signs 8 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a7654382a4528542a7917691a96142513240))).map Grid.toRows)
private def box36647_14_gram1035_run8 : Option (Grid 11) := box36647_14_gram1035_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1035_run8_eq : (box36647_14_gram1035_run0.bind (run row36647Orientation.signs 8 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a7654382a4528542a7917691a96142513240)) = box36647_14_gram1035_run8 := by decide +kernel

private def box36647_14_gram1035_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1035_run8.bind (run row36647Orientation.signs 8 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a765))).map Grid.toRows)
private def box36647_14_gram1035_run16 : Option (Grid 11) := box36647_14_gram1035_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1035_run16_eq : (box36647_14_gram1035_run8.bind (run row36647Orientation.signs 8 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a765)) = box36647_14_gram1035_run16 := by decide +kernel

private def box36647_14_gram1035_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1035_run16.bind (run row36647Orientation.signs 8 0x7432324043977496429672a5a785a76593a47694924374927482))).map Grid.toRows)
private def box36647_14_gram1035_run24 : Option (Grid 11) := box36647_14_gram1035_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1035_run24_eq : (box36647_14_gram1035_run16.bind (run row36647Orientation.signs 8 0x7432324043977496429672a5a785a76593a47694924374927482)) = box36647_14_gram1035_run24 := by decide +kernel

private def box36647_14_gram1035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1035_run24.bind (run row36647Orientation.signs 5 0x74323240439774964296))).map Grid.toRows)
private def box36647_14_gram1035_run32 : Option (Grid 11) := box36647_14_gram1035_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1035_run32_eq : (box36647_14_gram1035_run24.bind (run row36647Orientation.signs 5 0x74323240439774964296)) = box36647_14_gram1035_run32 := by decide +kernel

private theorem box36647_14_gram1035_run : box36647_14_gram1034_left.bind (run row36647Orientation.signs 37 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a7654382a4528542a7917691a9614251324082a642a6a49621656184916486544372) = box36647_14_gram1035_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a7654382a4528542a7917691a9614251324082a642a6a49621656184916486544372 box36647_14_gram1035_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a7654382a4528542a7917691a96142513240 box36647_14_gram1035_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a765 box36647_14_gram1035_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x7432324043977496429672a5a785a76593a47694924374927482 box36647_14_gram1035_run24_eq (box36647_14_gram1035_run32_eq))))

def box36647_14_gram1035 : Tree 11 := .close 37 0x7432324043977496429672a5a785a76593a4769492437492748243829372873232407496927672a5a7654382a4528542a7917691a9614251324082a642a6a49621656184916486544372
private theorem box36647_14_gram1035_checked : box36647_14_gram1035.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1034_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1035_run (by decide +kernel)

private def box36647_14_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1034_right.bind (run row36647Orientation.signs 8 0x927676a5a785a7657694926474927482654287328541324082a6429672a586a492a4a2644382a4614251324081a942969276216592a461844372a462))).map Grid.toRows)
private def box36647_14_gram1036_run0 : Option (Grid 11) := box36647_14_gram1036_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1036_run0_eq : (box36647_14_gram1034_right.bind (run row36647Orientation.signs 8 0x927676a5a785a7657694926474927482654287328541324082a6429672a586a492a4a2644382a4614251324081a942969276216592a461844372a462)) = box36647_14_gram1036_run0 := by decide +kernel

private def box36647_14_gram1036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1036_run0.bind (run row36647Orientation.signs 8 0x927676a5a785a7657694926474927482654287328541324082a6429672a586a492a4a2644382a46142513240))).map Grid.toRows)
private def box36647_14_gram1036_run8 : Option (Grid 11) := box36647_14_gram1036_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1036_run8_eq : (box36647_14_gram1036_run0.bind (run row36647Orientation.signs 8 0x927676a5a785a7657694926474927482654287328541324082a6429672a586a492a4a2644382a46142513240)) = box36647_14_gram1036_run8 := by decide +kernel

private def box36647_14_gram1036_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1036_run8.bind (run row36647Orientation.signs 8 0x927676a5a785a7657694926474927482654287328541324082a64296))).map Grid.toRows)
private def box36647_14_gram1036_run16 : Option (Grid 11) := box36647_14_gram1036_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1036_run16_eq : (box36647_14_gram1036_run8.bind (run row36647Orientation.signs 8 0x927676a5a785a7657694926474927482654287328541324082a64296)) = box36647_14_gram1036_run16 := by decide +kernel

private def box36647_14_gram1036_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1036_run16.bind (run row36647Orientation.signs 6 0x927676a5a785a76576949264))).map Grid.toRows)
private def box36647_14_gram1036_run24 : Option (Grid 11) := box36647_14_gram1036_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1036_run24_eq : (box36647_14_gram1036_run16.bind (run row36647Orientation.signs 6 0x927676a5a785a76576949264)) = box36647_14_gram1036_run24 := by decide +kernel

private theorem box36647_14_gram1036_run : box36647_14_gram1034_right.bind (run row36647Orientation.signs 30 0x927676a5a785a7657694926474927482654287328541324082a6429672a586a492a4a2644382a4614251324081a942969276216592a461844372a462) = box36647_14_gram1036_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x927676a5a785a7657694926474927482654287328541324082a6429672a586a492a4a2644382a4614251324081a942969276216592a461844372a462 box36647_14_gram1036_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x927676a5a785a7657694926474927482654287328541324082a6429672a586a492a4a2644382a46142513240 box36647_14_gram1036_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x927676a5a785a7657694926474927482654287328541324082a64296 box36647_14_gram1036_run16_eq (box36647_14_gram1036_run24_eq)))

def box36647_14_gram1036 : Tree 11 := .close 30 0x927676a5a785a7657694926474927482654287328541324082a6429672a586a492a4a2644382a4614251324081a942969276216592a461844372a462
private theorem box36647_14_gram1036_checked : box36647_14_gram1036.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1034_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1036_run (by decide +kernel)

def box36647_14_gram1034 : Tree 11 := .split 43 0x72a5a791a9619154715495a682a674967691a96195617154749676914051825471549164504242512165618481a99164a96174517165769461849164615281a921a66184915481a9a9649564865491548154a4517451 4 6 (-163680793849423) box36647_14_gram1035 box36647_14_gram1036
private theorem box36647_14_gram1034_checked : box36647_14_gram1034.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1030_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1034_run box36647_14_gram1034_left_eq box36647_14_gram1034_right_eq box36647_14_gram1035_checked box36647_14_gram1036_checked

def box36647_14_gram1030 : Tree 11 := .split 3 0x42a6a2659564 4 5 (139024183135517) box36647_14_gram1031 box36647_14_gram1034
private theorem box36647_14_gram1030_checked : box36647_14_gram1030.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1022_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1030_run box36647_14_gram1030_left_eq box36647_14_gram1030_right_eq box36647_14_gram1031_checked box36647_14_gram1034_checked

def box36647_14_gram1022 : Tree 11 := .split 1 0x9864 5 6 (77382656350752) box36647_14_gram1023 box36647_14_gram1030
theorem box36647_14_gram1022_checked : box36647_14_gram1022.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram998_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1022_run box36647_14_gram1022_left_eq box36647_14_gram1022_right_eq box36647_14_gram1023_checked box36647_14_gram1030_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
