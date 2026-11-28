module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram799_left.bind (run row12112Orientation.signs 27 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263b387b873b387b873b362b263))).map Grid.toRows)
private def box12112_24_gram800_run0 : Option (Grid 12) := box12112_24_gram800_run0Rows.map Grid.ofRows
private theorem box12112_24_gram800_run0_eq : (box12112_24_gram799_left.bind (run row12112Orientation.signs 27 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263b387b873b387b873b362b263)) = box12112_24_gram800_run0 := by decide +kernel

private theorem box12112_24_gram800_run : box12112_24_gram799_left.bind (run row12112Orientation.signs 27 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263b387b873b387b873b362b263) = box12112_24_gram800_run0 :=
  box12112_24_gram800_run0_eq

private def box12112_24_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram800_run0 0 0 3 6 (90191445375991) false).map Grid.toRows)
private def box12112_24_gram800_left : Option (Grid 12) := box12112_24_gram800_leftRows.map Grid.ofRows
private theorem box12112_24_gram800_left_eq : splitChild? row12112Orientation.signs box12112_24_gram800_run0 0 0 3 6 (90191445375991) false = box12112_24_gram800_left := by decide +kernel

private def box12112_24_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram800_run0 0 0 3 6 (90191445375991) true).map Grid.toRows)
private def box12112_24_gram800_right : Option (Grid 12) := box12112_24_gram800_rightRows.map Grid.ofRows
private theorem box12112_24_gram800_right_eq : splitChild? row12112Orientation.signs box12112_24_gram800_run0 0 0 3 6 (90191445375991) true = box12112_24_gram800_right := by decide +kernel

private def box12112_24_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram800_left.bind (run row12112Orientation.signs 9 0xb263b3727285b1737563b263726376836532))).map Grid.toRows)
private def box12112_24_gram801_run0 : Option (Grid 12) := box12112_24_gram801_run0Rows.map Grid.ofRows
private theorem box12112_24_gram801_run0_eq : (box12112_24_gram800_left.bind (run row12112Orientation.signs 9 0xb263b3727285b1737563b263726376836532)) = box12112_24_gram801_run0 := by decide +kernel

private theorem box12112_24_gram801_run : box12112_24_gram800_left.bind (run row12112Orientation.signs 9 0xb263b3727285b1737563b263726376836532) = box12112_24_gram801_run0 :=
  box12112_24_gram801_run0_eq

private def box12112_24_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram801_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
private def box12112_24_gram801_left : Option (Grid 12) := box12112_24_gram801_leftRows.map Grid.ofRows
private theorem box12112_24_gram801_left_eq : splitChild? row12112Orientation.signs box12112_24_gram801_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram801_left := by decide +kernel

private def box12112_24_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram801_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
private def box12112_24_gram801_right : Option (Grid 12) := box12112_24_gram801_rightRows.map Grid.ofRows
private theorem box12112_24_gram801_right_eq : splitChild? row12112Orientation.signs box12112_24_gram801_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram801_right := by decide +kernel

private def box12112_24_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram801_left.bind (run row12112Orientation.signs 7 0xb263b372b362b263b37272857283))).map Grid.toRows)
private def box12112_24_gram802_run0 : Option (Grid 12) := box12112_24_gram802_run0Rows.map Grid.ofRows
private theorem box12112_24_gram802_run0_eq : (box12112_24_gram801_left.bind (run row12112Orientation.signs 7 0xb263b372b362b263b37272857283)) = box12112_24_gram802_run0 := by decide +kernel

private theorem box12112_24_gram802_run : box12112_24_gram801_left.bind (run row12112Orientation.signs 7 0xb263b372b362b263b37272857283) = box12112_24_gram802_run0 :=
  box12112_24_gram802_run0_eq

private def box12112_24_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram802_run0 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram802_left : Option (Grid 12) := box12112_24_gram802_leftRows.map Grid.ofRows
private theorem box12112_24_gram802_left_eq : splitChild? row12112Orientation.signs box12112_24_gram802_run0 0 0 2 3 (39387517609917) false = box12112_24_gram802_left := by decide +kernel

private def box12112_24_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram802_run0 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram802_right : Option (Grid 12) := box12112_24_gram802_rightRows.map Grid.ofRows
private theorem box12112_24_gram802_right_eq : splitChild? row12112Orientation.signs box12112_24_gram802_run0 0 0 2 3 (39387517609917) true = box12112_24_gram802_right := by decide +kernel

private def box12112_24_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram802_left.bind (run row12112Orientation.signs 32 0x325151baa165b583b873a163b372b362a352b532b132a1325132a6b853b8a8b5a285b583b8738673b263b372b362a6327632b532a3b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b2635163b372b3625162653261322130))).map Grid.toRows)
private def box12112_24_gram803_run0 : Option (Grid 12) := box12112_24_gram803_run0Rows.map Grid.ofRows
private theorem box12112_24_gram803_run0_eq : (box12112_24_gram802_left.bind (run row12112Orientation.signs 32 0x325151baa165b583b873a163b372b362a352b532b132a1325132a6b853b8a8b5a285b583b8738673b263b372b362a6327632b532a3b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b2635163b372b3625162653261322130)) = box12112_24_gram803_run0 := by decide +kernel

private def box12112_24_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram803_run0.bind (run row12112Orientation.signs 21 0x325151baa165b583b873a163b372b362a352b532b132a1325132a6b853b8a8b5a285b583b8738673b263))).map Grid.toRows)
private def box12112_24_gram803_run32 : Option (Grid 12) := box12112_24_gram803_run32Rows.map Grid.ofRows
private theorem box12112_24_gram803_run32_eq : (box12112_24_gram803_run0.bind (run row12112Orientation.signs 21 0x325151baa165b583b873a163b372b362a352b532b132a1325132a6b853b8a8b5a285b583b8738673b263)) = box12112_24_gram803_run32 := by decide +kernel

private theorem box12112_24_gram803_run : box12112_24_gram802_left.bind (run row12112Orientation.signs 53 0x325151baa165b583b873a163b372b362a352b532b132a1325132a6b853b8a8b5a285b583b8738673b263b372b362a6327632b532a3b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b2635163b372b3625162653261322130) = box12112_24_gram803_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x325151baa165b583b873a163b372b362a352b532b132a1325132a6b853b8a8b5a285b583b8738673b263b372b362a6327632b532a3b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b2635163b372b3625162653261322130 box12112_24_gram803_run0_eq (box12112_24_gram803_run32_eq)

def box12112_24_gram803 : Tree 12 := .close 53 0x325151baa165b583b873a163b372b362a352b532b132a1325132a6b853b8a8b5a285b583b8738673b263b372b362a6327632b532a3b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b2635163b372b3625162653261322130
private theorem box12112_24_gram803_checked : box12112_24_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram802_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram803_run (by decide +kernel)

private def box12112_24_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram802_right.bind (run row12112Orientation.signs 32 0x728572b3b263b372b3627532728572b3b263b372b3627532728572b3b263b372b36275327285b263b372b36275327285b263b372b36275325132728572837563b263b3725162653261322130))).map Grid.toRows)
private def box12112_24_gram804_run0 : Option (Grid 12) := box12112_24_gram804_run0Rows.map Grid.ofRows
private theorem box12112_24_gram804_run0_eq : (box12112_24_gram802_right.bind (run row12112Orientation.signs 32 0x728572b3b263b372b3627532728572b3b263b372b3627532728572b3b263b372b36275327285b263b372b36275327285b263b372b36275325132728572837563b263b3725162653261322130)) = box12112_24_gram804_run0 := by decide +kernel

private def box12112_24_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram804_run0.bind (run row12112Orientation.signs 6 0x728572b3b263b372b3627532))).map Grid.toRows)
private def box12112_24_gram804_run32 : Option (Grid 12) := box12112_24_gram804_run32Rows.map Grid.ofRows
private theorem box12112_24_gram804_run32_eq : (box12112_24_gram804_run0.bind (run row12112Orientation.signs 6 0x728572b3b263b372b3627532)) = box12112_24_gram804_run32 := by decide +kernel

private theorem box12112_24_gram804_run : box12112_24_gram802_right.bind (run row12112Orientation.signs 38 0x728572b3b263b372b3627532728572b3b263b372b3627532728572b3b263b372b36275327285b263b372b36275327285b263b372b36275325132728572837563b263b3725162653261322130) = box12112_24_gram804_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x728572b3b263b372b3627532728572b3b263b372b3627532728572b3b263b372b36275327285b263b372b36275327285b263b372b36275325132728572837563b263b3725162653261322130 box12112_24_gram804_run0_eq (box12112_24_gram804_run32_eq)

private def box12112_24_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram804_run32 0 0 3 6 (78370006716073) false).map Grid.toRows)
private def box12112_24_gram804_left : Option (Grid 12) := box12112_24_gram804_leftRows.map Grid.ofRows
private theorem box12112_24_gram804_left_eq : splitChild? row12112Orientation.signs box12112_24_gram804_run32 0 0 3 6 (78370006716073) false = box12112_24_gram804_left := by decide +kernel

private def box12112_24_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram804_run32 0 0 3 6 (78370006716073) true).map Grid.toRows)
private def box12112_24_gram804_right : Option (Grid 12) := box12112_24_gram804_rightRows.map Grid.ofRows
private theorem box12112_24_gram804_right_eq : splitChild? row12112Orientation.signs box12112_24_gram804_run32 0 0 3 6 (78370006716073) true = box12112_24_gram804_right := by decide +kernel

private def box12112_24_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram804_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b5638153b36293626532b1329271532151bab1a5728591a4a19472b3b563b263b3729172b362a1528152653271327521532151baa2b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_24_gram805_run0 : Option (Grid 12) := box12112_24_gram805_run0Rows.map Grid.ofRows
private theorem box12112_24_gram805_run0_eq : (box12112_24_gram804_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b5638153b36293626532b1329271532151bab1a5728591a4a19472b3b563b263b3729172b362a1528152653271327521532151baa2b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b3626532)) = box12112_24_gram805_run0 := by decide +kernel

private def box12112_24_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram805_run0.bind (run row12112Orientation.signs 32 0xb1a5a1949183b5638153b36293626532b1329271532151bab1a5728591a4a19472b3b563b263b3729172b362a1528152653271327521532151baa2b8a8b57285))).map Grid.toRows)
private def box12112_24_gram805_run32 : Option (Grid 12) := box12112_24_gram805_run32Rows.map Grid.ofRows
private theorem box12112_24_gram805_run32_eq : (box12112_24_gram805_run0.bind (run row12112Orientation.signs 32 0xb1a5a1949183b5638153b36293626532b1329271532151bab1a5728591a4a19472b3b563b263b3729172b362a1528152653271327521532151baa2b8a8b57285)) = box12112_24_gram805_run32 := by decide +kernel

private theorem box12112_24_gram805_run : box12112_24_gram804_left.bind (run row12112Orientation.signs 64 0xb1a5a1949183b5638153b36293626532b1329271532151bab1a5728591a4a19472b3b563b263b3729172b362a1528152653271327521532151baa2b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b3626532) = box12112_24_gram805_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0xb1a5a1949183b5638153b36293626532b1329271532151bab1a5728591a4a19472b3b563b263b3729172b362a1528152653271327521532151baa2b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b3626532 box12112_24_gram805_run0_eq (box12112_24_gram805_run32_eq)

def box12112_24_gram805 : Tree 12 := .close 64 0xb1a5a1949183b5638153b36293626532b1329271532151bab1a5728591a4a19472b3b563b263b3729172b362a1528152653271327521532151baa2b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b3626532
private theorem box12112_24_gram805_checked : box12112_24_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram804_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram805_run (by decide +kernel)

private def box12112_24_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram804_right.bind (run row12112Orientation.signs 18 0x51bab1a5a194b5639172a1526532b13271325132927153b8a2b8a8b572b3b873b563b362))).map Grid.toRows)
private def box12112_24_gram806_run0 : Option (Grid 12) := box12112_24_gram806_run0Rows.map Grid.ofRows
private theorem box12112_24_gram806_run0_eq : (box12112_24_gram804_right.bind (run row12112Orientation.signs 18 0x51bab1a5a194b5639172a1526532b13271325132927153b8a2b8a8b572b3b873b563b362)) = box12112_24_gram806_run0 := by decide +kernel

private theorem box12112_24_gram806_run : box12112_24_gram804_right.bind (run row12112Orientation.signs 18 0x51bab1a5a194b5639172a1526532b13271325132927153b8a2b8a8b572b3b873b563b362) = box12112_24_gram806_run0 :=
  box12112_24_gram806_run0_eq

def box12112_24_gram806 : Tree 12 := .close 18 0x51bab1a5a194b5639172a1526532b13271325132927153b8a2b8a8b572b3b873b563b362
private theorem box12112_24_gram806_checked : box12112_24_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram804_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram806_run (by decide +kernel)

def box12112_24_gram804 : Tree 12 := .split 38 0x728572b3b263b372b3627532728572b3b263b372b3627532728572b3b263b372b36275327285b263b372b36275327285b263b372b36275325132728572837563b263b3725162653261322130 3 6 (78370006716073) box12112_24_gram805 box12112_24_gram806
private theorem box12112_24_gram804_checked : box12112_24_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram802_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram804_run box12112_24_gram804_left_eq box12112_24_gram804_right_eq box12112_24_gram805_checked box12112_24_gram806_checked

def box12112_24_gram802 : Tree 12 := .split 7 0xb263b372b362b263b37272857283 2 3 (39387517609917) box12112_24_gram803 box12112_24_gram804
private theorem box12112_24_gram802_checked : box12112_24_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram801_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram802_run box12112_24_gram802_left_eq box12112_24_gram802_right_eq box12112_24_gram803_checked box12112_24_gram804_checked

private def box12112_24_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram801_right.bind (run row12112Orientation.signs 15 0x32b6b283b873b372b36232b672b3b372b362b263b372b3627283b263b372))).map Grid.toRows)
private def box12112_24_gram807_run0 : Option (Grid 12) := box12112_24_gram807_run0Rows.map Grid.ofRows
private theorem box12112_24_gram807_run0_eq : (box12112_24_gram801_right.bind (run row12112Orientation.signs 15 0x32b6b283b873b372b36232b672b3b372b362b263b372b3627283b263b372)) = box12112_24_gram807_run0 := by decide +kernel

private theorem box12112_24_gram807_run : box12112_24_gram801_right.bind (run row12112Orientation.signs 15 0x32b6b283b873b372b36232b672b3b372b362b263b372b3627283b263b372) = box12112_24_gram807_run0 :=
  box12112_24_gram807_run0_eq

def box12112_24_gram807 : Tree 12 := .close 15 0x32b6b283b873b372b36232b672b3b372b362b263b372b3627283b263b372
private theorem box12112_24_gram807_checked : box12112_24_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram801_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram807_run (by decide +kernel)

def box12112_24_gram801 : Tree 12 := .split 9 0xb263b3727285b1737563b263726376836532 2 8 (-140224205541156) box12112_24_gram802 box12112_24_gram807
private theorem box12112_24_gram801_checked : box12112_24_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram800_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram801_run box12112_24_gram801_left_eq box12112_24_gram801_right_eq box12112_24_gram802_checked box12112_24_gram807_checked

private def box12112_24_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram800_right.bind (run row12112Orientation.signs 32 0x3251213051ba32b6a194b3729172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b873b5637563b263516376b2b3729172b3625162653271326132213053b832b6728582b372b3b873b5637563b26376b2b372b36272b3b263b372b36272857563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_24_gram808_run0 : Option (Grid 12) := box12112_24_gram808_run0Rows.map Grid.ofRows
private theorem box12112_24_gram808_run0_eq : (box12112_24_gram800_right.bind (run row12112Orientation.signs 32 0x3251213051ba32b6a194b3729172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b873b5637563b263516376b2b3729172b3625162653271326132213053b832b6728582b372b3b873b5637563b26376b2b372b36272b3b263b372b36272857563b2637263b362b3877683b873b263b3626532)) = box12112_24_gram808_run0 := by decide +kernel

private def box12112_24_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram808_run0.bind (run row12112Orientation.signs 31 0x3251213051ba32b6a194b3729172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b873b5637563b263516376b2b3729172b362))).map Grid.toRows)
private def box12112_24_gram808_run32 : Option (Grid 12) := box12112_24_gram808_run32Rows.map Grid.ofRows
private theorem box12112_24_gram808_run32_eq : (box12112_24_gram808_run0.bind (run row12112Orientation.signs 31 0x3251213051ba32b6a194b3729172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b873b5637563b263516376b2b3729172b362)) = box12112_24_gram808_run32 := by decide +kernel

private theorem box12112_24_gram808_run : box12112_24_gram800_right.bind (run row12112Orientation.signs 63 0x3251213051ba32b6a194b3729172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b873b5637563b263516376b2b3729172b3625162653271326132213053b832b6728582b372b3b873b5637563b26376b2b372b36272b3b263b372b36272857563b2637263b362b3877683b873b263b3626532) = box12112_24_gram808_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x3251213051ba32b6a194b3729172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b873b5637563b263516376b2b3729172b3625162653271326132213053b832b6728582b372b3b873b5637563b26376b2b372b36272b3b263b372b36272857563b2637263b362b3877683b873b263b3626532 box12112_24_gram808_run0_eq (box12112_24_gram808_run32_eq)

def box12112_24_gram808 : Tree 12 := .close 63 0x3251213051ba32b6a194b3729172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b873b5637563b263516376b2b3729172b3625162653271326132213053b832b6728582b372b3b873b5637563b26376b2b372b36272b3b263b372b36272857563b2637263b362b3877683b873b263b3626532
private theorem box12112_24_gram808_checked : box12112_24_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram800_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram808_run (by decide +kernel)

def box12112_24_gram800 : Tree 12 := .split 27 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263b387b873b387b873b362b263 3 6 (90191445375991) box12112_24_gram801 box12112_24_gram808
theorem box12112_24_gram800_checked : box12112_24_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram799_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram800_run box12112_24_gram800_left_eq box12112_24_gram800_right_eq box12112_24_gram801_checked box12112_24_gram808_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
