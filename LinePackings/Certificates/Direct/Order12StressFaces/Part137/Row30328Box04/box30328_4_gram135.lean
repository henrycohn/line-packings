module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram134_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram135_run0 : Option (Grid 12) := box30328_4_gram135_run0Rows.map Grid.ofRows
private theorem box30328_4_gram135_run0_eq : (box30328_4_gram134_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_4_gram135_run0 := by decide +kernel

private theorem box30328_4_gram135_run : box30328_4_gram134_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_4_gram135_run0 :=
  box30328_4_gram135_run0_eq

private def box30328_4_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram135_run0 0 0 0 5 (181091730033100) false).map Grid.toRows)
private def box30328_4_gram135_left : Option (Grid 12) := box30328_4_gram135_leftRows.map Grid.ofRows
private theorem box30328_4_gram135_left_eq : splitChild? row30328Orientation.signs box30328_4_gram135_run0 0 0 0 5 (181091730033100) false = box30328_4_gram135_left := by decide +kernel

private def box30328_4_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram135_run0 0 0 0 5 (181091730033100) true).map Grid.toRows)
private def box30328_4_gram135_right : Option (Grid 12) := box30328_4_gram135_rightRows.map Grid.ofRows
private theorem box30328_4_gram135_right_eq : splitChild? row30328Orientation.signs box30328_4_gram135_run0 0 0 0 5 (181091730033100) true = box30328_4_gram135_right := by decide +kernel

private def box30328_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram135_left.bind (run row30328Orientation.signs 5 0x61204210b052a0512150))).map Grid.toRows)
private def box30328_4_gram136_run0 : Option (Grid 12) := box30328_4_gram136_run0Rows.map Grid.ofRows
private theorem box30328_4_gram136_run0_eq : (box30328_4_gram135_left.bind (run row30328Orientation.signs 5 0x61204210b052a0512150)) = box30328_4_gram136_run0 := by decide +kernel

private theorem box30328_4_gram136_run : box30328_4_gram135_left.bind (run row30328Orientation.signs 5 0x61204210b052a0512150) = box30328_4_gram136_run0 :=
  box30328_4_gram136_run0_eq

private def box30328_4_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram136_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram136_left : Option (Grid 12) := box30328_4_gram136_leftRows.map Grid.ofRows
private theorem box30328_4_gram136_left_eq : splitChild? row30328Orientation.signs box30328_4_gram136_run0 0 0 0 7 (86612758542120) false = box30328_4_gram136_left := by decide +kernel

private def box30328_4_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram136_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram136_right : Option (Grid 12) := box30328_4_gram136_rightRows.map Grid.ofRows
private theorem box30328_4_gram136_right_eq : splitChild? row30328Orientation.signs box30328_4_gram136_run0 0 0 0 7 (86612758542120) true = box30328_4_gram136_right := by decide +kernel

private theorem box30328_4_gram137_run : box30328_4_gram136_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram136_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram136_left

private def box30328_4_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram136_left 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram137_left : Option (Grid 12) := box30328_4_gram137_leftRows.map Grid.ofRows
private theorem box30328_4_gram137_left_eq : splitChild? row30328Orientation.signs box30328_4_gram136_left 0 0 5 7 (-181870717206320) false = box30328_4_gram137_left := by decide +kernel

private def box30328_4_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram136_left 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram137_right : Option (Grid 12) := box30328_4_gram137_rightRows.map Grid.ofRows
private theorem box30328_4_gram137_right_eq : splitChild? row30328Orientation.signs box30328_4_gram136_left 0 0 5 7 (-181870717206320) true = box30328_4_gram137_right := by decide +kernel

private def box30328_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram137_left.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0531021ba317053b731b782b5a0b5b0a5b3a2a3726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b0a5a3726372b052a051a1b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0a2a051a8b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram138_run0 : Option (Grid 12) := box30328_4_gram138_run0Rows.map Grid.ofRows
private theorem box30328_4_gram138_run0_eq : (box30328_4_gram137_left.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0531021ba317053b731b782b5a0b5b0a5b3a2a3726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b0a5a3726372b052a051a1b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0a2a051a8b5a1b5a0b5b2a5ba75)) = box30328_4_gram138_run0 := by decide +kernel

private def box30328_4_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram138_run0.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0531021ba317053b731b782b5a0b5b0a5b3a2a3726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5a372b052))).map Grid.toRows)
private def box30328_4_gram138_run32 : Option (Grid 12) := box30328_4_gram138_run32Rows.map Grid.ofRows
private theorem box30328_4_gram138_run32_eq : (box30328_4_gram138_run0.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0531021ba317053b731b782b5a0b5b0a5b3a2a3726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5a372b052)) = box30328_4_gram138_run32 := by decide +kernel

private def box30328_4_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram138_run32.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a0))).map Grid.toRows)
private def box30328_4_gram138_run64 : Option (Grid 12) := box30328_4_gram138_run64Rows.map Grid.ofRows
private theorem box30328_4_gram138_run64_eq : (box30328_4_gram138_run32.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a0)) = box30328_4_gram138_run64 := by decide +kernel

private def box30328_4_gram138_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram138_run64.bind (run row30328Orientation.signs 10 0x61a991849872917281726172873232a082b692a6))).map Grid.toRows)
private def box30328_4_gram138_run96 : Option (Grid 12) := box30328_4_gram138_run96Rows.map Grid.ofRows
private theorem box30328_4_gram138_run96_eq : (box30328_4_gram138_run64.bind (run row30328Orientation.signs 10 0x61a991849872917281726172873232a082b692a6)) = box30328_4_gram138_run96 := by decide +kernel

private theorem box30328_4_gram138_run : box30328_4_gram137_left.bind (run row30328Orientation.signs 106 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0531021ba317053b731b782b5a0b5b0a5b3a2a3726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b0a5a3726372b052a051a1b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0a2a051a8b5a1b5a0b5b2a5ba75) = box30328_4_gram138_run96 :=
  run_from_eq row30328Orientation.signs 32 74 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0531021ba317053b731b782b5a0b5b0a5b3a2a3726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b0a5a3726372b052a051a1b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0a2a051a8b5a1b5a0b5b2a5ba75 box30328_4_gram138_run0_eq (run_from_eq row30328Orientation.signs 32 42 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0531021ba317053b731b782b5a0b5b0a5b3a2a3726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5a372b052 box30328_4_gram138_run32_eq (run_from_eq row30328Orientation.signs 32 10 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a0 box30328_4_gram138_run64_eq (box30328_4_gram138_run96_eq)))

def box30328_4_gram138 : Tree 12 := .close 106 0x61a991849872917281726172873232a082b692a68653825365b297a2a372a6b063b871b0b2a082a072a032a08670637053b792a6a0b5b0a58073a8538753b3a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0531021ba317053b731b782b5a0b5b0a5b3a2a3726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b0a5a3726372b052a051a1b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0a2a051a8b5a1b5a0b5b2a5ba75
private theorem box30328_4_gram138_checked : box30328_4_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram138_run (by decide +kernel)

private def box30328_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram137_right.bind (run row30328Orientation.signs 32 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b071b0b2a072a032a0b37063703170b31092a665b297a2a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a072b571a5a672a3726372a0726072b052b271b071a051a1b071b072a03270712092a672b571a5a672a072b052b071a051a1b0b2a072a071a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram139_run0 : Option (Grid 12) := box30328_4_gram139_run0Rows.map Grid.ofRows
private theorem box30328_4_gram139_run0_eq : (box30328_4_gram137_right.bind (run row30328Orientation.signs 32 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b071b0b2a072a032a0b37063703170b31092a665b297a2a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a072b571a5a672a3726372a0726072b052b271b071a051a1b071b072a03270712092a672b571a5a672a072b052b071a051a1b0b2a072a071a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_4_gram139_run0 := by decide +kernel

private def box30328_4_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram139_run0.bind (run row30328Orientation.signs 32 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b071b0b2a072a032a0b37063703170b31092a665b297a2a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a072b571a5a672a3726372a0726072b052))).map Grid.toRows)
private def box30328_4_gram139_run32 : Option (Grid 12) := box30328_4_gram139_run32Rows.map Grid.ofRows
private theorem box30328_4_gram139_run32_eq : (box30328_4_gram139_run0.bind (run row30328Orientation.signs 32 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b071b0b2a072a032a0b37063703170b31092a665b297a2a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a072b571a5a672a3726372a0726072b052)) = box30328_4_gram139_run32 := by decide +kernel

private def box30328_4_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram139_run32.bind (run row30328Orientation.signs 32 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b0))).map Grid.toRows)
private def box30328_4_gram139_run64 : Option (Grid 12) := box30328_4_gram139_run64Rows.map Grid.ofRows
private theorem box30328_4_gram139_run64_eq : (box30328_4_gram139_run32.bind (run row30328Orientation.signs 32 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b0)) = box30328_4_gram139_run64 := by decide +kernel

private def box30328_4_gram139_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram139_run64.bind (run row30328Orientation.signs 32 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0))).map Grid.toRows)
private def box30328_4_gram139_run96 : Option (Grid 12) := box30328_4_gram139_run96Rows.map Grid.ofRows
private theorem box30328_4_gram139_run96_eq : (box30328_4_gram139_run64.bind (run row30328Orientation.signs 32 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0)) = box30328_4_gram139_run96 := by decide +kernel

private def box30328_4_gram139_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram139_run96.bind (run row30328Orientation.signs 9 0x938298729342873243617261984193416431))).map Grid.toRows)
private def box30328_4_gram139_run128 : Option (Grid 12) := box30328_4_gram139_run128Rows.map Grid.ofRows
private theorem box30328_4_gram139_run128_eq : (box30328_4_gram139_run96.bind (run row30328Orientation.signs 9 0x938298729342873243617261984193416431)) = box30328_4_gram139_run128 := by decide +kernel

private theorem box30328_4_gram139_run : box30328_4_gram137_right.bind (run row30328Orientation.signs 137 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b071b0b2a072a032a0b37063703170b31092a665b297a2a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a072b571a5a672a3726372a0726072b052b271b071a051a1b071b072a03270712092a672b571a5a672a072b052b071a051a1b0b2a072a071a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_4_gram139_run128 :=
  run_from_eq row30328Orientation.signs 32 105 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b071b0b2a072a032a0b37063703170b31092a665b297a2a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a072b571a5a672a3726372a0726072b052b271b071a051a1b071b072a03270712092a672b571a5a672a072b052b071a051a1b0b2a072a071a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75 box30328_4_gram139_run0_eq (run_from_eq row30328Orientation.signs 32 73 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b071b0b2a072a032a0b37063703170b31092a665b297a2a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a072b571a5a672a3726372a0726072b052 box30328_4_gram139_run32_eq (run_from_eq row30328Orientation.signs 32 41 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b0 box30328_4_gram139_run64_eq (run_from_eq row30328Orientation.signs 32 9 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0 box30328_4_gram139_run96_eq (box30328_4_gram139_run128_eq))))

def box30328_4_gram139 : Tree 12 := .close 137 0x9382987293428732436172619841934164318231423197a093a0316081306310321064a961a963b843b831b790a782b680b6429692769176217690768673875397a2637261726052a43260719761a6b065b0a1b072a032a0b37071606510b310531061a963b843b853b731b792a64296a2b5b1a5867390a2a672a372637291726172a0726072b052b071a05187b0a6b0a1b071b0b2a072a032a0b37063703170b31092a665b297a2a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a072b571a5a672a3726372a0726072b052b271b071a051a1b071b072a03270712092a672b571a5a672a072b052b071a051a1b0b2a072a071a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75
private theorem box30328_4_gram139_checked : box30328_4_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram137_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram139_run (by decide +kernel)

def box30328_4_gram137 : Tree 12 := .split 0 0x0 5 7 (-181870717206320) box30328_4_gram138 box30328_4_gram139
private theorem box30328_4_gram137_checked : box30328_4_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram136_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram137_run box30328_4_gram137_left_eq box30328_4_gram137_right_eq box30328_4_gram138_checked box30328_4_gram139_checked

private theorem box30328_4_gram140_run : box30328_4_gram136_right.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram136_right :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram136_right

private def box30328_4_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram136_right 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram140_left : Option (Grid 12) := box30328_4_gram140_leftRows.map Grid.ofRows
private theorem box30328_4_gram140_left_eq : splitChild? row30328Orientation.signs box30328_4_gram136_right 0 0 5 7 (-181870717206320) false = box30328_4_gram140_left := by decide +kernel

private def box30328_4_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram136_right 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram140_right : Option (Grid 12) := box30328_4_gram140_rightRows.map Grid.ofRows
private theorem box30328_4_gram140_right_eq : splitChild? row30328Orientation.signs box30328_4_gram136_right 0 0 5 7 (-181870717206320) true = box30328_4_gram140_right := by decide +kernel

private def box30328_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram140_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram141_run0 : Option (Grid 12) := box30328_4_gram141_run0Rows.map Grid.ofRows
private theorem box30328_4_gram141_run0_eq : (box30328_4_gram140_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram141_run0 := by decide +kernel

private theorem box30328_4_gram141_run : box30328_4_gram140_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram141_run0 :=
  box30328_4_gram141_run0_eq

def box30328_4_gram141 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram141_checked : box30328_4_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram140_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram141_run (by decide +kernel)

private def box30328_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram140_right.bind (run row30328Orientation.signs 26 0xa372a051a1b072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram142_run0 : Option (Grid 12) := box30328_4_gram142_run0Rows.map Grid.ofRows
private theorem box30328_4_gram142_run0_eq : (box30328_4_gram140_right.bind (run row30328Orientation.signs 26 0xa372a051a1b072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b5a0b5b2a5b0a5ba75)) = box30328_4_gram142_run0 := by decide +kernel

private theorem box30328_4_gram142_run : box30328_4_gram140_right.bind (run row30328Orientation.signs 26 0xa372a051a1b072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b5a0b5b2a5b0a5ba75) = box30328_4_gram142_run0 :=
  box30328_4_gram142_run0_eq

private def box30328_4_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram142_run0 0 0 0 5 (169281858596727) false).map Grid.toRows)
private def box30328_4_gram142_left : Option (Grid 12) := box30328_4_gram142_leftRows.map Grid.ofRows
private theorem box30328_4_gram142_left_eq : splitChild? row30328Orientation.signs box30328_4_gram142_run0 0 0 0 5 (169281858596727) false = box30328_4_gram142_left := by decide +kernel

private def box30328_4_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram142_run0 0 0 0 5 (169281858596727) true).map Grid.toRows)
private def box30328_4_gram142_right : Option (Grid 12) := box30328_4_gram142_rightRows.map Grid.ofRows
private theorem box30328_4_gram142_right_eq : splitChild? row30328Orientation.signs box30328_4_gram142_run0 0 0 0 5 (169281858596727) true = box30328_4_gram142_right := by decide +kernel

private def box30328_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram142_left.bind (run row30328Orientation.signs 32 0x635232a063b8a0b565838653a253a3726372b05265326571a05172a032a063b853b786738753a253a3726372a1b0b2a072a032a0b370531063b853b7a0b5b0a5a372b05286b1a051a1b0b2a072a032a0b3703170a0b5b0a5a37261723172b052a051a1b071b0b3a0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a032a02150))).map Grid.toRows)
private def box30328_4_gram143_run0 : Option (Grid 12) := box30328_4_gram143_run0Rows.map Grid.ofRows
private theorem box30328_4_gram143_run0_eq : (box30328_4_gram142_left.bind (run row30328Orientation.signs 32 0x635232a063b8a0b565838653a253a3726372b05265326571a05172a032a063b853b786738753a253a3726372a1b0b2a072a032a0b370531063b853b7a0b5b0a5a372b05286b1a051a1b0b2a072a032a0b3703170a0b5b0a5a37261723172b052a051a1b071b0b3a0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a032a02150)) = box30328_4_gram143_run0 := by decide +kernel

private def box30328_4_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram143_run0.bind (run row30328Orientation.signs 32 0x635232a063b8a0b565838653a253a3726372b05265326571a05172a032a063b853b786738753a253a3726372a1b0b2a072a032a0b370531063b853b7a0b5b0a5))).map Grid.toRows)
private def box30328_4_gram143_run32 : Option (Grid 12) := box30328_4_gram143_run32Rows.map Grid.ofRows
private theorem box30328_4_gram143_run32_eq : (box30328_4_gram143_run0.bind (run row30328Orientation.signs 32 0x635232a063b8a0b565838653a253a3726372b05265326571a05172a032a063b853b786738753a253a3726372a1b0b2a072a032a0b370531063b853b7a0b5b0a5)) = box30328_4_gram143_run32 := by decide +kernel

private theorem box30328_4_gram143_run : box30328_4_gram142_left.bind (run row30328Orientation.signs 64 0x635232a063b8a0b565838653a253a3726372b05265326571a05172a032a063b853b786738753a253a3726372a1b0b2a072a032a0b370531063b853b7a0b5b0a5a372b05286b1a051a1b0b2a072a032a0b3703170a0b5b0a5a37261723172b052a051a1b071b0b3a0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a032a02150) = box30328_4_gram143_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x635232a063b8a0b565838653a253a3726372b05265326571a05172a032a063b853b786738753a253a3726372a1b0b2a072a032a0b370531063b853b7a0b5b0a5a372b05286b1a051a1b0b2a072a032a0b3703170a0b5b0a5a37261723172b052a051a1b071b0b3a0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a032a02150 box30328_4_gram143_run0_eq (box30328_4_gram143_run32_eq)

def box30328_4_gram143 : Tree 12 := .close 64 0x635232a063b8a0b565838653a253a3726372b05265326571a05172a032a063b853b786738753a253a3726372a1b0b2a072a032a0b370531063b853b7a0b5b0a5a372b05286b1a051a1b0b2a072a032a0b3703170a0b5b0a5a37261723172b052a051a1b071b0b3a0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a032a02150
private theorem box30328_4_gram143_checked : box30328_4_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram142_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram143_run (by decide +kernel)

private def box30328_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram142_right.bind (run row30328Orientation.signs 32 0x60b880b6b0a580738653637260728762b052a051a1b0b2a032a0867063b882b6a2b572b5a0b5b1a5b0a580738753825365b2a372b052a051a1b0b2a032a08670b3105310a2b5a0b5b1a5b0a58073a372b052a051ba2187b0a1b0b2a082a032a031708230a8b7a0b5b0a58073a8538753a37231726072b052b27132a05370725071502150))).map Grid.toRows)
private def box30328_4_gram144_run0 : Option (Grid 12) := box30328_4_gram144_run0Rows.map Grid.ofRows
private theorem box30328_4_gram144_run0_eq : (box30328_4_gram142_right.bind (run row30328Orientation.signs 32 0x60b880b6b0a580738653637260728762b052a051a1b0b2a032a0867063b882b6a2b572b5a0b5b1a5b0a580738753825365b2a372b052a051a1b0b2a032a08670b3105310a2b5a0b5b1a5b0a58073a372b052a051ba2187b0a1b0b2a082a032a031708230a8b7a0b5b0a58073a8538753a37231726072b052b27132a05370725071502150)) = box30328_4_gram144_run0 := by decide +kernel

private def box30328_4_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram144_run0.bind (run row30328Orientation.signs 32 0x60b880b6b0a580738653637260728762b052a051a1b0b2a032a0867063b882b6a2b572b5a0b5b1a5b0a580738753825365b2a372b052a051a1b0b2a032a08670b3105310))).map Grid.toRows)
private def box30328_4_gram144_run32 : Option (Grid 12) := box30328_4_gram144_run32Rows.map Grid.ofRows
private theorem box30328_4_gram144_run32_eq : (box30328_4_gram144_run0.bind (run row30328Orientation.signs 32 0x60b880b6b0a580738653637260728762b052a051a1b0b2a032a0867063b882b6a2b572b5a0b5b1a5b0a580738753825365b2a372b052a051a1b0b2a032a08670b3105310)) = box30328_4_gram144_run32 := by decide +kernel

private def box30328_4_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram144_run32.bind (run row30328Orientation.signs 2 0x60b880b6))).map Grid.toRows)
private def box30328_4_gram144_run64 : Option (Grid 12) := box30328_4_gram144_run64Rows.map Grid.ofRows
private theorem box30328_4_gram144_run64_eq : (box30328_4_gram144_run32.bind (run row30328Orientation.signs 2 0x60b880b6)) = box30328_4_gram144_run64 := by decide +kernel

private theorem box30328_4_gram144_run : box30328_4_gram142_right.bind (run row30328Orientation.signs 66 0x60b880b6b0a580738653637260728762b052a051a1b0b2a032a0867063b882b6a2b572b5a0b5b1a5b0a580738753825365b2a372b052a051a1b0b2a032a08670b3105310a2b5a0b5b1a5b0a58073a372b052a051ba2187b0a1b0b2a082a032a031708230a8b7a0b5b0a58073a8538753a37231726072b052b27132a05370725071502150) = box30328_4_gram144_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x60b880b6b0a580738653637260728762b052a051a1b0b2a032a0867063b882b6a2b572b5a0b5b1a5b0a580738753825365b2a372b052a051a1b0b2a032a08670b3105310a2b5a0b5b1a5b0a58073a372b052a051ba2187b0a1b0b2a082a032a031708230a8b7a0b5b0a58073a8538753a37231726072b052b27132a05370725071502150 box30328_4_gram144_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x60b880b6b0a580738653637260728762b052a051a1b0b2a032a0867063b882b6a2b572b5a0b5b1a5b0a580738753825365b2a372b052a051a1b0b2a032a08670b3105310 box30328_4_gram144_run32_eq (box30328_4_gram144_run64_eq))

def box30328_4_gram144 : Tree 12 := .close 66 0x60b880b6b0a580738653637260728762b052a051a1b0b2a032a0867063b882b6a2b572b5a0b5b1a5b0a580738753825365b2a372b052a051a1b0b2a032a08670b3105310a2b5a0b5b1a5b0a58073a372b052a051ba2187b0a1b0b2a082a032a031708230a8b7a0b5b0a58073a8538753a37231726072b052b27132a05370725071502150
private theorem box30328_4_gram144_checked : box30328_4_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram142_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram144_run (by decide +kernel)

def box30328_4_gram142 : Tree 12 := .split 26 0xa372a051a1b072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b5a0b5b2a5b0a5ba75 0 5 (169281858596727) box30328_4_gram143 box30328_4_gram144
private theorem box30328_4_gram142_checked : box30328_4_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram140_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram142_run box30328_4_gram142_left_eq box30328_4_gram142_right_eq box30328_4_gram143_checked box30328_4_gram144_checked

def box30328_4_gram140 : Tree 12 := .split 0 0x0 5 7 (-181870717206320) box30328_4_gram141 box30328_4_gram142
private theorem box30328_4_gram140_checked : box30328_4_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram136_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram140_run box30328_4_gram140_left_eq box30328_4_gram140_right_eq box30328_4_gram141_checked box30328_4_gram142_checked

def box30328_4_gram136 : Tree 12 := .split 5 0x61204210b052a0512150 0 7 (86612758542120) box30328_4_gram137 box30328_4_gram140
private theorem box30328_4_gram136_checked : box30328_4_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram135_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram136_run box30328_4_gram136_left_eq box30328_4_gram136_right_eq box30328_4_gram137_checked box30328_4_gram140_checked

private def box30328_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram135_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_4_gram145_run0 : Option (Grid 12) := box30328_4_gram145_run0Rows.map Grid.ofRows
private theorem box30328_4_gram145_run0_eq : (box30328_4_gram135_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_4_gram145_run0 := by decide +kernel

private theorem box30328_4_gram145_run : box30328_4_gram135_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_4_gram145_run0 :=
  box30328_4_gram145_run0_eq

private def box30328_4_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram145_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram145_left : Option (Grid 12) := box30328_4_gram145_leftRows.map Grid.ofRows
private theorem box30328_4_gram145_left_eq : splitChild? row30328Orientation.signs box30328_4_gram145_run0 0 0 0 7 (86612758542120) false = box30328_4_gram145_left := by decide +kernel

private def box30328_4_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram145_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram145_right : Option (Grid 12) := box30328_4_gram145_rightRows.map Grid.ofRows
private theorem box30328_4_gram145_right_eq : splitChild? row30328Orientation.signs box30328_4_gram145_run0 0 0 0 7 (86612758542120) true = box30328_4_gram145_right := by decide +kernel

private theorem box30328_4_gram146_run : box30328_4_gram145_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram145_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram145_left

private def box30328_4_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram145_left 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram146_left : Option (Grid 12) := box30328_4_gram146_leftRows.map Grid.ofRows
private theorem box30328_4_gram146_left_eq : splitChild? row30328Orientation.signs box30328_4_gram145_left 0 0 5 7 (-181870717206320) false = box30328_4_gram146_left := by decide +kernel

private def box30328_4_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram145_left 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram146_right : Option (Grid 12) := box30328_4_gram146_rightRows.map Grid.ofRows
private theorem box30328_4_gram146_right_eq : splitChild? row30328Orientation.signs box30328_4_gram145_left 0 0 5 7 (-181870717206320) true = box30328_4_gram146_right := by decide +kernel

private def box30328_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram146_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram147_run0 : Option (Grid 12) := box30328_4_gram147_run0Rows.map Grid.ofRows
private theorem box30328_4_gram147_run0_eq : (box30328_4_gram146_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram147_run0 := by decide +kernel

private theorem box30328_4_gram147_run : box30328_4_gram146_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram147_run0 :=
  box30328_4_gram147_run0_eq

def box30328_4_gram147 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram147_checked : box30328_4_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram146_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram147_run (by decide +kernel)

private def box30328_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram146_right.bind (run row30328Orientation.signs 32 0x92a6a0b5b0a5b0a2a0b1a1b0b2a072a0a0b5b0a5b0a2a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a072b5a0b5b0a5b0a2a0b1a1b0b2a0a0b571a5b0a5b0a2a0b1b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b052b2a121bab0a5ba75))).map Grid.toRows)
private def box30328_4_gram148_run0 : Option (Grid 12) := box30328_4_gram148_run0Rows.map Grid.ofRows
private theorem box30328_4_gram148_run0_eq : (box30328_4_gram146_right.bind (run row30328Orientation.signs 32 0x92a6a0b5b0a5b0a2a0b1a1b0b2a072a0a0b5b0a5b0a2a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a072b5a0b5b0a5b0a2a0b1a1b0b2a0a0b571a5b0a5b0a2a0b1b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b052b2a121bab0a5ba75)) = box30328_4_gram148_run0 := by decide +kernel

private def box30328_4_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram148_run0.bind (run row30328Orientation.signs 19 0x92a6a0b5b0a5b0a2a0b1a1b0b2a072a0a0b5b0a5b0a2a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a0))).map Grid.toRows)
private def box30328_4_gram148_run32 : Option (Grid 12) := box30328_4_gram148_run32Rows.map Grid.ofRows
private theorem box30328_4_gram148_run32_eq : (box30328_4_gram148_run0.bind (run row30328Orientation.signs 19 0x92a6a0b5b0a5b0a2a0b1a1b0b2a072a0a0b5b0a5b0a2a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a0)) = box30328_4_gram148_run32 := by decide +kernel

private theorem box30328_4_gram148_run : box30328_4_gram146_right.bind (run row30328Orientation.signs 51 0x92a6a0b5b0a5b0a2a0b1a1b0b2a072a0a0b5b0a5b0a2a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a072b5a0b5b0a5b0a2a0b1a1b0b2a0a0b571a5b0a5b0a2a0b1b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b052b2a121bab0a5ba75) = box30328_4_gram148_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x92a6a0b5b0a5b0a2a0b1a1b0b2a072a0a0b5b0a5b0a2a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a072b5a0b5b0a5b0a2a0b1a1b0b2a0a0b571a5b0a5b0a2a0b1b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b052b2a121bab0a5ba75 box30328_4_gram148_run0_eq (box30328_4_gram148_run32_eq)

private def box30328_4_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram148_run32 0 0 0 5 (192901601469472) false).map Grid.toRows)
private def box30328_4_gram148_left : Option (Grid 12) := box30328_4_gram148_leftRows.map Grid.ofRows
private theorem box30328_4_gram148_left_eq : splitChild? row30328Orientation.signs box30328_4_gram148_run32 0 0 0 5 (192901601469472) false = box30328_4_gram148_left := by decide +kernel

private def box30328_4_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram148_run32 0 0 0 5 (192901601469472) true).map Grid.toRows)
private def box30328_4_gram148_right : Option (Grid 12) := box30328_4_gram148_rightRows.map Grid.ofRows
private theorem box30328_4_gram148_right_eq : splitChild? row30328Orientation.signs box30328_4_gram148_run32 0 0 0 5 (192901601469472) true = box30328_4_gram148_right := by decide +kernel

private def box30328_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram148_left.bind (run row30328Orientation.signs 32 0x719676b565838673875365b297a26372537261727152a2b1b271b26172617621a1b071b072a032a0531061a963b831b792a6a2b5a0b5b1a5b0a5a672a3729172b05286b1a2b1a051ba21a6b0a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a597a2a372a1726172317260727152b052a2b17251a051ba21a1b071b0b2a032702150))).map Grid.toRows)
private def box30328_4_gram149_run0 : Option (Grid 12) := box30328_4_gram149_run0Rows.map Grid.ofRows
private theorem box30328_4_gram149_run0_eq : (box30328_4_gram148_left.bind (run row30328Orientation.signs 32 0x719676b565838673875365b297a26372537261727152a2b1b271b26172617621a1b071b072a032a0531061a963b831b792a6a2b5a0b5b1a5b0a5a672a3729172b05286b1a2b1a051ba21a6b0a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a597a2a372a1726172317260727152b052a2b17251a051ba21a1b071b0b2a032702150)) = box30328_4_gram149_run0 := by decide +kernel

private def box30328_4_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram149_run0.bind (run row30328Orientation.signs 32 0x719676b565838673875365b297a26372537261727152a2b1b271b26172617621a1b071b072a032a0531061a963b831b792a6a2b5a0b5b1a5b0a5a672a3729172b052))).map Grid.toRows)
private def box30328_4_gram149_run32 : Option (Grid 12) := box30328_4_gram149_run32Rows.map Grid.ofRows
private theorem box30328_4_gram149_run32_eq : (box30328_4_gram149_run0.bind (run row30328Orientation.signs 32 0x719676b565838673875365b297a26372537261727152a2b1b271b26172617621a1b071b072a032a0531061a963b831b792a6a2b5a0b5b1a5b0a5a672a3729172b052)) = box30328_4_gram149_run32 := by decide +kernel

private def box30328_4_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram149_run32.bind (run row30328Orientation.signs 1 0x7196))).map Grid.toRows)
private def box30328_4_gram149_run64 : Option (Grid 12) := box30328_4_gram149_run64Rows.map Grid.ofRows
private theorem box30328_4_gram149_run64_eq : (box30328_4_gram149_run32.bind (run row30328Orientation.signs 1 0x7196)) = box30328_4_gram149_run64 := by decide +kernel

private theorem box30328_4_gram149_run : box30328_4_gram148_left.bind (run row30328Orientation.signs 65 0x719676b565838673875365b297a26372537261727152a2b1b271b26172617621a1b071b072a032a0531061a963b831b792a6a2b5a0b5b1a5b0a5a672a3729172b05286b1a2b1a051ba21a6b0a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a597a2a372a1726172317260727152b052a2b17251a051ba21a1b071b0b2a032702150) = box30328_4_gram149_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x719676b565838673875365b297a26372537261727152a2b1b271b26172617621a1b071b072a032a0531061a963b831b792a6a2b5a0b5b1a5b0a5a672a3729172b05286b1a2b1a051ba21a6b0a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a597a2a372a1726172317260727152b052a2b17251a051ba21a1b071b0b2a032702150 box30328_4_gram149_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x719676b565838673875365b297a26372537261727152a2b1b271b26172617621a1b071b072a032a0531061a963b831b792a6a2b5a0b5b1a5b0a5a672a3729172b052 box30328_4_gram149_run32_eq (box30328_4_gram149_run64_eq))

def box30328_4_gram149 : Tree 12 := .close 65 0x719676b565838673875365b297a26372537261727152a2b1b271b26172617621a1b071b072a032a0531061a963b831b792a6a2b5a0b5b1a5b0a5a672a3729172b05286b1a2b1a051ba21a6b0a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a597a2a372a1726172317260727152b052a2b17251a051ba21a1b071b0b2a032702150
private theorem box30328_4_gram149_checked : box30328_4_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram148_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram149_run (by decide +kernel)

private def box30328_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram148_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram150_run0 : Option (Grid 12) := box30328_4_gram150_run0Rows.map Grid.ofRows
private theorem box30328_4_gram150_run0_eq : (box30328_4_gram148_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram150_run0 := by decide +kernel

private theorem box30328_4_gram150_run : box30328_4_gram148_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram150_run0 :=
  box30328_4_gram150_run0_eq

def box30328_4_gram150 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram150_checked : box30328_4_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram148_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram150_run (by decide +kernel)

def box30328_4_gram148 : Tree 12 := .split 51 0x92a6a0b5b0a5b0a2a0b1a1b0b2a072a0a0b5b0a5b0a2a0b1ba21a1b0b2a0b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a072b5a0b5b0a5b0a2a0b1a1b0b2a0a0b571a5b0a5b0a2a0b1b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b052b2a121bab0a5ba75 0 5 (192901601469472) box30328_4_gram149 box30328_4_gram150
private theorem box30328_4_gram148_checked : box30328_4_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram146_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram148_run box30328_4_gram148_left_eq box30328_4_gram148_right_eq box30328_4_gram149_checked box30328_4_gram150_checked

def box30328_4_gram146 : Tree 12 := .split 0 0x0 5 7 (-181870717206320) box30328_4_gram147 box30328_4_gram148
private theorem box30328_4_gram146_checked : box30328_4_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram145_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram146_run box30328_4_gram146_left_eq box30328_4_gram146_right_eq box30328_4_gram147_checked box30328_4_gram148_checked

private def box30328_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram145_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram151_run0 : Option (Grid 12) := box30328_4_gram151_run0Rows.map Grid.ofRows
private theorem box30328_4_gram151_run0_eq : (box30328_4_gram145_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram151_run0 := by decide +kernel

private theorem box30328_4_gram151_run : box30328_4_gram145_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram151_run0 :=
  box30328_4_gram151_run0_eq

def box30328_4_gram151 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram151_checked : box30328_4_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram145_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram151_run (by decide +kernel)

def box30328_4_gram145 : Tree 12 := .split 2 0x61202150 0 7 (86612758542120) box30328_4_gram146 box30328_4_gram151
private theorem box30328_4_gram145_checked : box30328_4_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram135_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram145_run box30328_4_gram145_left_eq box30328_4_gram145_right_eq box30328_4_gram146_checked box30328_4_gram151_checked

def box30328_4_gram135 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (181091730033100) box30328_4_gram136 box30328_4_gram145
theorem box30328_4_gram135_checked : box30328_4_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram135_run box30328_4_gram135_left_eq box30328_4_gram135_right_eq box30328_4_gram136_checked box30328_4_gram145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
