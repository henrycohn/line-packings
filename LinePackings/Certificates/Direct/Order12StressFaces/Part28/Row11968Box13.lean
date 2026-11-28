module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11968_13_start : Option (Grid 12) := box11968_13_startRows.map Grid.ofRows
private theorem box11968_13_start_eq : (some (angleStart row11968Pattern row11968Cuts (208590549928640, 208959985835573))) = box11968_13_start := by decide +kernel

private def box11968_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_start.bind (run row11968Orientation.signs 30 0xb592b372763261322130a3b8a3b732768273b1738763b263b3726372617276322130b3763276b2637263b3726372763232766173b263a7b2b3727632))).map Grid.toRows)
private def box11968_13_gram0_run0 : Option (Grid 12) := box11968_13_gram0_run0Rows.map Grid.ofRows
private theorem box11968_13_gram0_run0_eq : (box11968_13_start.bind (run row11968Orientation.signs 30 0xb592b372763261322130a3b8a3b732768273b1738763b263b3726372617276322130b3763276b2637263b3726372763232766173b263a7b2b3727632)) = box11968_13_gram0_run0 := by decide +kernel

private theorem box11968_13_gram0_run : box11968_13_start.bind (run row11968Orientation.signs 30 0xb592b372763261322130a3b8a3b732768273b1738763b263b3726372617276322130b3763276b2637263b3726372763232766173b263a7b2b3727632) = box11968_13_gram0_run0 :=
  box11968_13_gram0_run0_eq

private def box11968_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram0_run0 0 0 5 11 (-102616339247496) false).map Grid.toRows)
private def box11968_13_gram0_left : Option (Grid 12) := box11968_13_gram0_leftRows.map Grid.ofRows
private theorem box11968_13_gram0_left_eq : splitChild? row11968Orientation.signs box11968_13_gram0_run0 0 0 5 11 (-102616339247496) false = box11968_13_gram0_left := by decide +kernel

private def box11968_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram0_run0 0 0 5 11 (-102616339247496) true).map Grid.toRows)
private def box11968_13_gram0_right : Option (Grid 12) := box11968_13_gram0_rightRows.map Grid.ofRows
private theorem box11968_13_gram0_right_eq : splitChild? row11968Orientation.signs box11968_13_gram0_run0 0 0 5 11 (-102616339247496) true = box11968_13_gram0_right := by decide +kernel

private def box11968_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram0_left.bind (run row11968Orientation.signs 32 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b7619721978796928682b5b2857285a875b3759365a7839783b5838273a163637291726132972161982197879692867285a875b375a683b5838273876381636372917261329721219792867285b3759365a1949783b583518382738763a2536372917297627285b375a3759365a78397838753b5929382653265b853b853b7928682b5))).map Grid.toRows)
private def box11968_13_gram1_run0 : Option (Grid 12) := box11968_13_gram1_run0Rows.map Grid.ofRows
private theorem box11968_13_gram1_run0_eq : (box11968_13_gram0_left.bind (run row11968Orientation.signs 32 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b7619721978796928682b5b2857285a875b3759365a7839783b5838273a163637291726132972161982197879692867285a875b375a683b5838273876381636372917261329721219792867285b3759365a1949783b583518382738763a2536372917297627285b375a3759365a78397838753b5929382653265b853b853b7928682b5)) = box11968_13_gram1_run0 := by decide +kernel

private def box11968_13_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram1_run0.bind (run row11968Orientation.signs 32 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b7619721978796928682b5b2857285a875b3759365a7839783b5838273a163637291726132972161982197879692867285a875b375a683b58382738763816363729172))).map Grid.toRows)
private def box11968_13_gram1_run32 : Option (Grid 12) := box11968_13_gram1_run32Rows.map Grid.ofRows
private theorem box11968_13_gram1_run32_eq : (box11968_13_gram1_run0.bind (run row11968Orientation.signs 32 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b7619721978796928682b5b2857285a875b3759365a7839783b5838273a163637291726132972161982197879692867285a875b375a683b58382738763816363729172)) = box11968_13_gram1_run32 := by decide +kernel

private def box11968_13_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram1_run32.bind (run row11968Orientation.signs 32 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b76197))).map Grid.toRows)
private def box11968_13_gram1_run64 : Option (Grid 12) := box11968_13_gram1_run64Rows.map Grid.ofRows
private theorem box11968_13_gram1_run64_eq : (box11968_13_gram1_run32.bind (run row11968Orientation.signs 32 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b76197)) = box11968_13_gram1_run64 := by decide +kernel

private def box11968_13_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram1_run64.bind (run row11968Orientation.signs 2 0x91a4a163))).map Grid.toRows)
private def box11968_13_gram1_run96 : Option (Grid 12) := box11968_13_gram1_run96Rows.map Grid.ofRows
private theorem box11968_13_gram1_run96_eq : (box11968_13_gram1_run64.bind (run row11968Orientation.signs 2 0x91a4a163)) = box11968_13_gram1_run96 := by decide +kernel

private theorem box11968_13_gram1_run : box11968_13_gram0_left.bind (run row11968Orientation.signs 98 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b7619721978796928682b5b2857285a875b3759365a7839783b5838273a163637291726132972161982197879692867285a875b375a683b5838273876381636372917261329721219792867285b3759365a1949783b583518382738763a2536372917297627285b375a3759365a78397838753b5929382653265b853b853b7928682b5) = box11968_13_gram1_run96 :=
  run_from_eq row11968Orientation.signs 32 66 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b7619721978796928682b5b2857285a875b3759365a7839783b5838273a163637291726132972161982197879692867285a875b375a683b5838273876381636372917261329721219792867285b3759365a1949783b583518382738763a2536372917297627285b375a3759365a78397838753b5929382653265b853b853b7928682b5 box11968_13_gram1_run0_eq (run_from_eq row11968Orientation.signs 32 34 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b7619721978796928682b5b2857285a875b3759365a7839783b5838273a163637291726132972161982197879692867285a875b375a683b58382738763816363729172 box11968_13_gram1_run32_eq (run_from_eq row11968Orientation.signs 32 2 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b76197 box11968_13_gram1_run64_eq (box11968_13_gram1_run96_eq)))

def box11968_13_gram1 : Tree 12 := .close 98 0x91a4a1636153a972637291727132a751972151baa2b7619721979286a7b57285a194a7839783a6838273a1635163b592b972a9726372b172b1327132a9419721a2b7619721978796928682b5b2857285a875b3759365a7839783b5838273a163637291726132972161982197879692867285a875b375a683b5838273876381636372917261329721219792867285b3759365a1949783b583518382738763a2536372917297627285b375a3759365a78397838753b5929382653265b853b853b7928682b5
private theorem box11968_13_gram1_checked : box11968_13_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box11968_13_gram1_run (by decide +kernel)

private def box11968_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram0_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_13_gram2_run0 : Option (Grid 12) := box11968_13_gram2_run0Rows.map Grid.ofRows
private theorem box11968_13_gram2_run0_eq : (box11968_13_gram0_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_13_gram2_run0 := by decide +kernel

private theorem box11968_13_gram2_run : box11968_13_gram0_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_13_gram2_run0 :=
  box11968_13_gram2_run0_eq

private def box11968_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram2_run0 0 0 5 6 (124857553895700) false).map Grid.toRows)
private def box11968_13_gram2_left : Option (Grid 12) := box11968_13_gram2_leftRows.map Grid.ofRows
private theorem box11968_13_gram2_left_eq : splitChild? row11968Orientation.signs box11968_13_gram2_run0 0 0 5 6 (124857553895700) false = box11968_13_gram2_left := by decide +kernel

private def box11968_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram2_run0 0 0 5 6 (124857553895700) true).map Grid.toRows)
private def box11968_13_gram2_right : Option (Grid 12) := box11968_13_gram2_rightRows.map Grid.ofRows
private theorem box11968_13_gram2_right_eq : splitChild? row11968Orientation.signs box11968_13_gram2_run0 0 0 5 6 (124857553895700) true = box11968_13_gram2_right := by decide +kernel

private def box11968_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram2_left.bind (run row11968Orientation.signs 32 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a19482736592637297328732972187969586538692867285a9759365826582736592637297328732972187969586538692867285936582658273659263729721879692867285827397218796728587329721538692867285826582738763659263729172976297329286728582738763637272858732936582656592928682655362))).map Grid.toRows)
private def box11968_13_gram3_run0 : Option (Grid 12) := box11968_13_gram3_run0Rows.map Grid.ofRows
private theorem box11968_13_gram3_run0_eq : (box11968_13_gram2_left.bind (run row11968Orientation.signs 32 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a19482736592637297328732972187969586538692867285a9759365826582736592637297328732972187969586538692867285936582658273659263729721879692867285827397218796728587329721538692867285826582738763659263729172976297329286728582738763637272858732936582656592928682655362)) = box11968_13_gram3_run0 := by decide +kernel

private def box11968_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram3_run0.bind (run row11968Orientation.signs 32 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a19482736592637297328732972187969586538692867285a97593658265827365926372973287329721879695865386928672859365826582736592637297218796))).map Grid.toRows)
private def box11968_13_gram3_run32 : Option (Grid 12) := box11968_13_gram3_run32Rows.map Grid.ofRows
private theorem box11968_13_gram3_run32_eq : (box11968_13_gram3_run0.bind (run row11968Orientation.signs 32 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a19482736592637297328732972187969586538692867285a97593658265827365926372973287329721879695865386928672859365826582736592637297218796)) = box11968_13_gram3_run32 := by decide +kernel

private def box11968_13_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram3_run32.bind (run row11968Orientation.signs 32 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a194))).map Grid.toRows)
private def box11968_13_gram3_run64 : Option (Grid 12) := box11968_13_gram3_run64Rows.map Grid.ofRows
private theorem box11968_13_gram3_run64_eq : (box11968_13_gram3_run32.bind (run row11968Orientation.signs 32 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a194)) = box11968_13_gram3_run64 := by decide +kernel

private def box11968_13_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram3_run64.bind (run row11968Orientation.signs 22 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a2638163659263729172973287326132))).map Grid.toRows)
private def box11968_13_gram3_run96 : Option (Grid 12) := box11968_13_gram3_run96Rows.map Grid.ofRows
private theorem box11968_13_gram3_run96_eq : (box11968_13_gram3_run64.bind (run row11968Orientation.signs 22 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a2638163659263729172973287326132)) = box11968_13_gram3_run96 := by decide +kernel

private theorem box11968_13_gram3_run : box11968_13_gram2_left.bind (run row11968Orientation.signs 118 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a19482736592637297328732972187969586538692867285a9759365826582736592637297328732972187969586538692867285936582658273659263729721879692867285827397218796728587329721538692867285826582738763659263729172976297329286728582738763637272858732936582656592928682655362) = box11968_13_gram3_run96 :=
  run_from_eq row11968Orientation.signs 32 86 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a19482736592637297328732972187969586538692867285a9759365826582736592637297328732972187969586538692867285936582658273659263729721879692867285827397218796728587329721538692867285826582738763659263729172976297329286728582738763637272858732936582656592928682655362 box11968_13_gram3_run0_eq (run_from_eq row11968Orientation.signs 32 54 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a19482736592637297328732972187969586538692867285a97593658265827365926372973287329721879695865386928672859365826582736592637297218796 box11968_13_gram3_run32_eq (run_from_eq row11968Orientation.signs 32 22 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a194 box11968_13_gram3_run64_eq (box11968_13_gram3_run96_eq)))

private def box11968_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram3_run96 0 0 5 11 (-65149315674912) false).map Grid.toRows)
private def box11968_13_gram3_left : Option (Grid 12) := box11968_13_gram3_leftRows.map Grid.ofRows
private theorem box11968_13_gram3_left_eq : splitChild? row11968Orientation.signs box11968_13_gram3_run96 0 0 5 11 (-65149315674912) false = box11968_13_gram3_left := by decide +kernel

private def box11968_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram3_run96 0 0 5 11 (-65149315674912) true).map Grid.toRows)
private def box11968_13_gram3_right : Option (Grid 12) := box11968_13_gram3_rightRows.map Grid.ofRows
private theorem box11968_13_gram3_right_eq : splitChild? row11968Orientation.signs box11968_13_gram3_run96 0 0 5 11 (-65149315674912) true = box11968_13_gram3_right := by decide +kernel

private def box11968_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram3_left.bind (run row11968Orientation.signs 32 0x61a7619771a691a4a194a18381636372a9529732a6326132a271a941a2319721a3216198a3b795869286b376a7b5a2857285a87593658265a194a1838273a2638163659263729172973287326132a941a321))).map Grid.toRows)
private def box11968_13_gram4_run0 : Option (Grid 12) := box11968_13_gram4_run0Rows.map Grid.ofRows
private theorem box11968_13_gram4_run0_eq : (box11968_13_gram3_left.bind (run row11968Orientation.signs 32 0x61a7619771a691a4a194a18381636372a9529732a6326132a271a941a2319721a3216198a3b795869286b376a7b5a2857285a87593658265a194a1838273a2638163659263729172973287326132a941a321)) = box11968_13_gram4_run0 := by decide +kernel

private def box11968_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram4_run0.bind (run row11968Orientation.signs 9 0x61a7619771a691a4a194a18381636372a952))).map Grid.toRows)
private def box11968_13_gram4_run32 : Option (Grid 12) := box11968_13_gram4_run32Rows.map Grid.ofRows
private theorem box11968_13_gram4_run32_eq : (box11968_13_gram4_run0.bind (run row11968Orientation.signs 9 0x61a7619771a691a4a194a18381636372a952)) = box11968_13_gram4_run32 := by decide +kernel

private theorem box11968_13_gram4_run : box11968_13_gram3_left.bind (run row11968Orientation.signs 41 0x61a7619771a691a4a194a18381636372a9529732a6326132a271a941a2319721a3216198a3b795869286b376a7b5a2857285a87593658265a194a1838273a2638163659263729172973287326132a941a321) = box11968_13_gram4_run32 :=
  run_from_eq row11968Orientation.signs 32 9 0x61a7619771a691a4a194a18381636372a9529732a6326132a271a941a2319721a3216198a3b795869286b376a7b5a2857285a87593658265a194a1838273a2638163659263729172973287326132a941a321 box11968_13_gram4_run0_eq (box11968_13_gram4_run32_eq)

def box11968_13_gram4 : Tree 12 := .close 41 0x61a7619771a691a4a194a18381636372a9529732a6326132a271a941a2319721a3216198a3b795869286b376a7b5a2857285a87593658265a194a1838273a2638163659263729172973287326132a941a321
private theorem box11968_13_gram4_checked : box11968_13_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11968_13_gram4_run (by decide +kernel)

private def box11968_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram3_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_13_gram5_run0 : Option (Grid 12) := box11968_13_gram5_run0Rows.map Grid.ofRows
private theorem box11968_13_gram5_run0_eq : (box11968_13_gram3_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_13_gram5_run0 := by decide +kernel

private theorem box11968_13_gram5_run : box11968_13_gram3_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_13_gram5_run0 :=
  box11968_13_gram5_run0_eq

def box11968_13_gram5 : Tree 12 := .close 1 0xa7b5
private theorem box11968_13_gram5_checked : box11968_13_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box11968_13_gram5_run (by decide +kernel)

def box11968_13_gram3 : Tree 12 := .split 118 0xa3b7879653869286b376a2857285a975a87593658265a194a1838273a26381636592637291729732873261329721a321a3b7879695869286b376a2857285a975a87593658265a1948273a26365926372973287329721a321a2b787969586538692867285a97593658265a19482736592637297328732972187969586538692867285a9759365826582736592637297328732972187969586538692867285936582658273659263729721879692867285827397218796728587329721538692867285826582738763659263729172976297329286728582738763637272858732936582656592928682655362 5 11 (-65149315674912) box11968_13_gram4 box11968_13_gram5
private theorem box11968_13_gram3_checked : box11968_13_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11968_13_gram3_run box11968_13_gram3_left_eq box11968_13_gram3_right_eq box11968_13_gram4_checked box11968_13_gram5_checked

private def box11968_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram2_right.bind (run row11968Orientation.signs 2 0x53765176))).map Grid.toRows)
private def box11968_13_gram6_run0 : Option (Grid 12) := box11968_13_gram6_run0Rows.map Grid.ofRows
private theorem box11968_13_gram6_run0_eq : (box11968_13_gram2_right.bind (run row11968Orientation.signs 2 0x53765176)) = box11968_13_gram6_run0 := by decide +kernel

private theorem box11968_13_gram6_run : box11968_13_gram2_right.bind (run row11968Orientation.signs 2 0x53765176) = box11968_13_gram6_run0 :=
  box11968_13_gram6_run0_eq

private def box11968_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram6_run0 0 0 5 11 (-65149315674912) false).map Grid.toRows)
private def box11968_13_gram6_left : Option (Grid 12) := box11968_13_gram6_leftRows.map Grid.ofRows
private theorem box11968_13_gram6_left_eq : splitChild? row11968Orientation.signs box11968_13_gram6_run0 0 0 5 11 (-65149315674912) false = box11968_13_gram6_left := by decide +kernel

private def box11968_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram6_run0 0 0 5 11 (-65149315674912) true).map Grid.toRows)
private def box11968_13_gram6_right : Option (Grid 12) := box11968_13_gram6_rightRows.map Grid.ofRows
private theorem box11968_13_gram6_right_eq : splitChild? row11968Orientation.signs box11968_13_gram6_run0 0 0 5 11 (-65149315674912) true = box11968_13_gram6_right := by decide +kernel

private theorem box11968_13_gram7_run : box11968_13_gram6_left.bind (run row11968Orientation.signs 0 0x0) = box11968_13_gram6_left :=
  run_from_zero row11968Orientation.signs 0 box11968_13_gram6_left

private def box11968_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram6_left 0 0 5 6 (149837390617268) false).map Grid.toRows)
private def box11968_13_gram7_left : Option (Grid 12) := box11968_13_gram7_leftRows.map Grid.ofRows
private theorem box11968_13_gram7_left_eq : splitChild? row11968Orientation.signs box11968_13_gram6_left 0 0 5 6 (149837390617268) false = box11968_13_gram7_left := by decide +kernel

private def box11968_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram6_left 0 0 5 6 (149837390617268) true).map Grid.toRows)
private def box11968_13_gram7_right : Option (Grid 12) := box11968_13_gram7_rightRows.map Grid.ofRows
private theorem box11968_13_gram7_right_eq : splitChild? row11968Orientation.signs box11968_13_gram6_left 0 0 5 6 (149837390617268) true = box11968_13_gram7_right := by decide +kernel

private def box11968_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram7_left.bind (run row11968Orientation.signs 12 0xa87591729732873295869286a37597658765936582655362))).map Grid.toRows)
private def box11968_13_gram8_run0 : Option (Grid 12) := box11968_13_gram8_run0Rows.map Grid.ofRows
private theorem box11968_13_gram8_run0_eq : (box11968_13_gram7_left.bind (run row11968Orientation.signs 12 0xa87591729732873295869286a37597658765936582655362)) = box11968_13_gram8_run0 := by decide +kernel

private theorem box11968_13_gram8_run : box11968_13_gram7_left.bind (run row11968Orientation.signs 12 0xa87591729732873295869286a37597658765936582655362) = box11968_13_gram8_run0 :=
  box11968_13_gram8_run0_eq

private def box11968_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram8_run0 0 0 5 11 (-83882827461204) false).map Grid.toRows)
private def box11968_13_gram8_left : Option (Grid 12) := box11968_13_gram8_leftRows.map Grid.ofRows
private theorem box11968_13_gram8_left_eq : splitChild? row11968Orientation.signs box11968_13_gram8_run0 0 0 5 11 (-83882827461204) false = box11968_13_gram8_left := by decide +kernel

private def box11968_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_13_gram8_run0 0 0 5 11 (-83882827461204) true).map Grid.toRows)
private def box11968_13_gram8_right : Option (Grid 12) := box11968_13_gram8_rightRows.map Grid.ofRows
private theorem box11968_13_gram8_right_eq : splitChild? row11968Orientation.signs box11968_13_gram8_run0 0 0 5 11 (-83882827461204) true = box11968_13_gram8_right := by decide +kernel

private def box11968_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram8_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_13_gram9_run0 : Option (Grid 12) := box11968_13_gram9_run0Rows.map Grid.ofRows
private theorem box11968_13_gram9_run0_eq : (box11968_13_gram8_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_13_gram9_run0 := by decide +kernel

private theorem box11968_13_gram9_run : box11968_13_gram8_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_13_gram9_run0 :=
  box11968_13_gram9_run0_eq

def box11968_13_gram9 : Tree 12 := .close 1 0xb065
private theorem box11968_13_gram9_checked : box11968_13_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box11968_13_gram9_run (by decide +kernel)

private def box11968_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram8_right.bind (run row11968Orientation.signs 17 0x9176619591a461a3a18351838163a32161a7a986a875a194a986a7b587b5a6b5a2b5))).map Grid.toRows)
private def box11968_13_gram10_run0 : Option (Grid 12) := box11968_13_gram10_run0Rows.map Grid.ofRows
private theorem box11968_13_gram10_run0_eq : (box11968_13_gram8_right.bind (run row11968Orientation.signs 17 0x9176619591a461a3a18351838163a32161a7a986a875a194a986a7b587b5a6b5a2b5)) = box11968_13_gram10_run0 := by decide +kernel

private theorem box11968_13_gram10_run : box11968_13_gram8_right.bind (run row11968Orientation.signs 17 0x9176619591a461a3a18351838163a32161a7a986a875a194a986a7b587b5a6b5a2b5) = box11968_13_gram10_run0 :=
  box11968_13_gram10_run0_eq

def box11968_13_gram10 : Tree 12 := .close 17 0x9176619591a461a3a18351838163a32161a7a986a875a194a986a7b587b5a6b5a2b5
private theorem box11968_13_gram10_checked : box11968_13_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box11968_13_gram10_run (by decide +kernel)

def box11968_13_gram8 : Tree 12 := .split 12 0xa87591729732873295869286a37597658765936582655362 5 11 (-83882827461204) box11968_13_gram9 box11968_13_gram10
private theorem box11968_13_gram8_checked : box11968_13_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box11968_13_gram8_run box11968_13_gram8_left_eq box11968_13_gram8_right_eq box11968_13_gram9_checked box11968_13_gram10_checked

private def box11968_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram7_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_13_gram11_run0 : Option (Grid 12) := box11968_13_gram11_run0Rows.map Grid.ofRows
private theorem box11968_13_gram11_run0_eq : (box11968_13_gram7_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_13_gram11_run0 := by decide +kernel

private theorem box11968_13_gram11_run : box11968_13_gram7_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_13_gram11_run0 :=
  box11968_13_gram11_run0_eq

def box11968_13_gram11 : Tree 12 := .close 1 0xb065
private theorem box11968_13_gram11_checked : box11968_13_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box11968_13_gram11_run (by decide +kernel)

def box11968_13_gram7 : Tree 12 := .split 0 0x0 5 6 (149837390617268) box11968_13_gram8 box11968_13_gram11
private theorem box11968_13_gram7_checked : box11968_13_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box11968_13_gram7_run box11968_13_gram7_left_eq box11968_13_gram7_right_eq box11968_13_gram8_checked box11968_13_gram11_checked

private def box11968_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_13_gram6_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_13_gram12_run0 : Option (Grid 12) := box11968_13_gram12_run0Rows.map Grid.ofRows
private theorem box11968_13_gram12_run0_eq : (box11968_13_gram6_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_13_gram12_run0 := by decide +kernel

private theorem box11968_13_gram12_run : box11968_13_gram6_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_13_gram12_run0 :=
  box11968_13_gram12_run0_eq

def box11968_13_gram12 : Tree 12 := .close 1 0xa7b5
private theorem box11968_13_gram12_checked : box11968_13_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box11968_13_gram12_run (by decide +kernel)

def box11968_13_gram6 : Tree 12 := .split 2 0x53765176 5 11 (-65149315674912) box11968_13_gram7 box11968_13_gram12
private theorem box11968_13_gram6_checked : box11968_13_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11968_13_gram6_run box11968_13_gram6_left_eq box11968_13_gram6_right_eq box11968_13_gram7_checked box11968_13_gram12_checked

def box11968_13_gram2 : Tree 12 := .split 1 0xa7b5 5 6 (124857553895700) box11968_13_gram3 box11968_13_gram6
private theorem box11968_13_gram2_checked : box11968_13_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_13_gram2_run box11968_13_gram2_left_eq box11968_13_gram2_right_eq box11968_13_gram3_checked box11968_13_gram6_checked

def box11968_13_gram0 : Tree 12 := .split 30 0xb592b372763261322130a3b8a3b732768273b1738763b263b3726372617276322130b3763276b2637263b3726372763232766173b263a7b2b3727632 5 11 (-102616339247496) box11968_13_gram1 box11968_13_gram2
private theorem box11968_13_gram0_checked : box11968_13_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_13_start = true :=
  Tree.checkToFrom_split_eq box11968_13_gram0_run box11968_13_gram0_left_eq box11968_13_gram0_right_eq box11968_13_gram1_checked box11968_13_gram2_checked

def box11968_13 : CoherenceTree 12 := .box box11968_13_gram0

theorem box11968_13_checked : box11968_13.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11968_13_gram0)
    box11968_13_start_eq box11968_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
