module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram930_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_27_gram931_run0 : Option (Grid 12) := box12112_27_gram931_run0Rows.map Grid.ofRows
private theorem box12112_27_gram931_run0_eq : (box12112_27_gram930_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_27_gram931_run0 := by decide +kernel

private theorem box12112_27_gram931_run : box12112_27_gram930_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_27_gram931_run0 :=
  box12112_27_gram931_run0_eq

private def box12112_27_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram931_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram931_left : Option (Grid 12) := box12112_27_gram931_leftRows.map Grid.ofRows
private theorem box12112_27_gram931_left_eq : splitChild? row12112Orientation.signs box12112_27_gram931_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram931_left := by decide +kernel

private def box12112_27_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram931_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram931_right : Option (Grid 12) := box12112_27_gram931_rightRows.map Grid.ofRows
private theorem box12112_27_gram931_right_eq : splitChild? row12112Orientation.signs box12112_27_gram931_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram931_right := by decide +kernel

private theorem box12112_27_gram932_run : box12112_27_gram931_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram931_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram931_left

private def box12112_27_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram931_left 0 0 2 3 (75893301770879) false).map Grid.toRows)
private def box12112_27_gram932_left : Option (Grid 12) := box12112_27_gram932_leftRows.map Grid.ofRows
private theorem box12112_27_gram932_left_eq : splitChild? row12112Orientation.signs box12112_27_gram931_left 0 0 2 3 (75893301770879) false = box12112_27_gram932_left := by decide +kernel

private def box12112_27_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram931_left 0 0 2 3 (75893301770879) true).map Grid.toRows)
private def box12112_27_gram932_right : Option (Grid 12) := box12112_27_gram932_rightRows.map Grid.ofRows
private theorem box12112_27_gram932_right_eq : splitChild? row12112Orientation.signs box12112_27_gram931_left 0 0 2 3 (75893301770879) true = box12112_27_gram932_right := by decide +kernel

private def box12112_27_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram932_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130))).map Grid.toRows)
private def box12112_27_gram933_run0 : Option (Grid 12) := box12112_27_gram933_run0Rows.map Grid.ofRows
private theorem box12112_27_gram933_run0_eq : (box12112_27_gram932_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130)) = box12112_27_gram933_run0 := by decide +kernel

private theorem box12112_27_gram933_run : box12112_27_gram932_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130) = box12112_27_gram933_run0 :=
  box12112_27_gram933_run0_eq

private def box12112_27_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram933_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram933_left : Option (Grid 12) := box12112_27_gram933_leftRows.map Grid.ofRows
private theorem box12112_27_gram933_left_eq : splitChild? row12112Orientation.signs box12112_27_gram933_run0 0 0 3 6 (32307654408944) false = box12112_27_gram933_left := by decide +kernel

private def box12112_27_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram933_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram933_right : Option (Grid 12) := box12112_27_gram933_rightRows.map Grid.ofRows
private theorem box12112_27_gram933_right_eq : splitChild? row12112Orientation.signs box12112_27_gram933_run0 0 0 3 6 (32307654408944) true = box12112_27_gram933_right := by decide +kernel

private def box12112_27_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram933_left.bind (run row12112Orientation.signs 3 0x726376836032))).map Grid.toRows)
private def box12112_27_gram934_run0 : Option (Grid 12) := box12112_27_gram934_run0Rows.map Grid.ofRows
private theorem box12112_27_gram934_run0_eq : (box12112_27_gram933_left.bind (run row12112Orientation.signs 3 0x726376836032)) = box12112_27_gram934_run0 := by decide +kernel

private theorem box12112_27_gram934_run : box12112_27_gram933_left.bind (run row12112Orientation.signs 3 0x726376836032) = box12112_27_gram934_run0 :=
  box12112_27_gram934_run0_eq

private def box12112_27_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram934_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram934_left : Option (Grid 12) := box12112_27_gram934_leftRows.map Grid.ofRows
private theorem box12112_27_gram934_left_eq : splitChild? row12112Orientation.signs box12112_27_gram934_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram934_left := by decide +kernel

private def box12112_27_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram934_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram934_right : Option (Grid 12) := box12112_27_gram934_rightRows.map Grid.ofRows
private theorem box12112_27_gram934_right_eq : splitChild? row12112Orientation.signs box12112_27_gram934_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram934_right := by decide +kernel

private def box12112_27_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram934_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b376768372837263816386327683865265325382))).map Grid.toRows)
private def box12112_27_gram935_run0 : Option (Grid 12) := box12112_27_gram935_run0Rows.map Grid.ofRows
private theorem box12112_27_gram935_run0_eq : (box12112_27_gram934_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b376768372837263816386327683865265325382)) = box12112_27_gram935_run0 := by decide +kernel

private theorem box12112_27_gram935_run : box12112_27_gram934_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b376768372837263816386327683865265325382) = box12112_27_gram935_run0 :=
  box12112_27_gram935_run0_eq

private def box12112_27_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram935_run0 0 0 2 3 (67949432265433) false).map Grid.toRows)
private def box12112_27_gram935_left : Option (Grid 12) := box12112_27_gram935_leftRows.map Grid.ofRows
private theorem box12112_27_gram935_left_eq : splitChild? row12112Orientation.signs box12112_27_gram935_run0 0 0 2 3 (67949432265433) false = box12112_27_gram935_left := by decide +kernel

private def box12112_27_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram935_run0 0 0 2 3 (67949432265433) true).map Grid.toRows)
private def box12112_27_gram935_right : Option (Grid 12) := box12112_27_gram935_rightRows.map Grid.ofRows
private theorem box12112_27_gram935_right_eq : splitChild? row12112Orientation.signs box12112_27_gram935_run0 0 0 2 3 (67949432265433) true = box12112_27_gram935_right := by decide +kernel

private def box12112_27_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram935_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a1947283b563b263538291825182b37265328132713251322130))).map Grid.toRows)
private def box12112_27_gram936_run0 : Option (Grid 12) := box12112_27_gram936_run0Rows.map Grid.ofRows
private theorem box12112_27_gram936_run0_eq : (box12112_27_gram935_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a1947283b563b263538291825182b37265328132713251322130)) = box12112_27_gram936_run0 := by decide +kernel

private theorem box12112_27_gram936_run : box12112_27_gram935_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a1947283b563b263538291825182b37265328132713251322130) = box12112_27_gram936_run0 :=
  box12112_27_gram936_run0_eq

def box12112_27_gram936 : Tree 12 := .close 15 0x21b7b1a5a1947283b563b263538291825182b37265328132713251322130
private theorem box12112_27_gram936_checked : box12112_27_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram935_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram936_run (by decide +kernel)

private def box12112_27_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram935_right.bind (run row12112Orientation.signs 16 0x825151bab1a5a1949183b56353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram937_run0 : Option (Grid 12) := box12112_27_gram937_run0Rows.map Grid.ofRows
private theorem box12112_27_gram937_run0_eq : (box12112_27_gram935_right.bind (run row12112Orientation.signs 16 0x825151bab1a5a1949183b56353825182b37293626532b1328132513292712130)) = box12112_27_gram937_run0 := by decide +kernel

private theorem box12112_27_gram937_run : box12112_27_gram935_right.bind (run row12112Orientation.signs 16 0x825151bab1a5a1949183b56353825182b37293626532b1328132513292712130) = box12112_27_gram937_run0 :=
  box12112_27_gram937_run0_eq

def box12112_27_gram937 : Tree 12 := .close 16 0x825151bab1a5a1949183b56353825182b37293626532b1328132513292712130
private theorem box12112_27_gram937_checked : box12112_27_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram935_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram937_run (by decide +kernel)

def box12112_27_gram935 : Tree 12 := .split 15 0xb263b372b263b372b263b376768372837263816386327683865265325382 2 3 (67949432265433) box12112_27_gram936 box12112_27_gram937
private theorem box12112_27_gram935_checked : box12112_27_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram934_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram935_run box12112_27_gram935_left_eq box12112_27_gram935_right_eq box12112_27_gram936_checked box12112_27_gram937_checked

private def box12112_27_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram934_right.bind (run row12112Orientation.signs 32 0x6043436264324231403143214310421043b240814031b3878465b873b863b26343b2b3726532425154969586b263b372813251325386b276428576837283658281628632))).map Grid.toRows)
private def box12112_27_gram938_run0 : Option (Grid 12) := box12112_27_gram938_run0Rows.map Grid.ofRows
private theorem box12112_27_gram938_run0_eq : (box12112_27_gram934_right.bind (run row12112Orientation.signs 32 0x6043436264324231403143214310421043b240814031b3878465b873b863b26343b2b3726532425154969586b263b372813251325386b276428576837283658281628632)) = box12112_27_gram938_run0 := by decide +kernel

private def box12112_27_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram938_run0.bind (run row12112Orientation.signs 2 0x60434362))).map Grid.toRows)
private def box12112_27_gram938_run32 : Option (Grid 12) := box12112_27_gram938_run32Rows.map Grid.ofRows
private theorem box12112_27_gram938_run32_eq : (box12112_27_gram938_run0.bind (run row12112Orientation.signs 2 0x60434362)) = box12112_27_gram938_run32 := by decide +kernel

private theorem box12112_27_gram938_run : box12112_27_gram934_right.bind (run row12112Orientation.signs 34 0x6043436264324231403143214310421043b240814031b3878465b873b863b26343b2b3726532425154969586b263b372813251325386b276428576837283658281628632) = box12112_27_gram938_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x6043436264324231403143214310421043b240814031b3878465b873b863b26343b2b3726532425154969586b263b372813251325386b276428576837283658281628632 box12112_27_gram938_run0_eq (box12112_27_gram938_run32_eq)

def box12112_27_gram938 : Tree 12 := .close 34 0x6043436264324231403143214310421043b240814031b3878465b873b863b26343b2b3726532425154969586b263b372813251325386b276428576837283658281628632
private theorem box12112_27_gram938_checked : box12112_27_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram934_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram938_run (by decide +kernel)

def box12112_27_gram934 : Tree 12 := .split 3 0x726376836032 2 8 (-107299416468304) box12112_27_gram935 box12112_27_gram938
private theorem box12112_27_gram934_checked : box12112_27_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram933_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram934_run box12112_27_gram934_left_eq box12112_27_gram934_right_eq box12112_27_gram935_checked box12112_27_gram938_checked

private def box12112_27_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram933_right.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_27_gram939_run0 : Option (Grid 12) := box12112_27_gram939_run0Rows.map Grid.ofRows
private theorem box12112_27_gram939_run0_eq : (box12112_27_gram933_right.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_27_gram939_run0 := by decide +kernel

private theorem box12112_27_gram939_run : box12112_27_gram933_right.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_27_gram939_run0 :=
  box12112_27_gram939_run0_eq

private def box12112_27_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram939_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram939_left : Option (Grid 12) := box12112_27_gram939_leftRows.map Grid.ofRows
private theorem box12112_27_gram939_left_eq : splitChild? row12112Orientation.signs box12112_27_gram939_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram939_left := by decide +kernel

private def box12112_27_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram939_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram939_right : Option (Grid 12) := box12112_27_gram939_rightRows.map Grid.ofRows
private theorem box12112_27_gram939_right_eq : splitChild? row12112Orientation.signs box12112_27_gram939_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram939_right := by decide +kernel

private def box12112_27_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram939_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263918281329286b376768372838163863272857563865265325382))).map Grid.toRows)
private def box12112_27_gram940_run0 : Option (Grid 12) := box12112_27_gram940_run0Rows.map Grid.ofRows
private theorem box12112_27_gram940_run0_eq : (box12112_27_gram939_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263918281329286b376768372838163863272857563865265325382)) = box12112_27_gram940_run0 := by decide +kernel

private theorem box12112_27_gram940_run : box12112_27_gram939_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263918281329286b376768372838163863272857563865265325382) = box12112_27_gram940_run0 :=
  box12112_27_gram940_run0_eq

private def box12112_27_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram940_run0 0 0 2 3 (67949432265433) false).map Grid.toRows)
private def box12112_27_gram940_left : Option (Grid 12) := box12112_27_gram940_leftRows.map Grid.ofRows
private theorem box12112_27_gram940_left_eq : splitChild? row12112Orientation.signs box12112_27_gram940_run0 0 0 2 3 (67949432265433) false = box12112_27_gram940_left := by decide +kernel

private def box12112_27_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram940_run0 0 0 2 3 (67949432265433) true).map Grid.toRows)
private def box12112_27_gram940_right : Option (Grid 12) := box12112_27_gram940_rightRows.map Grid.ofRows
private theorem box12112_27_gram940_right_eq : splitChild? row12112Orientation.signs box12112_27_gram940_run0 0 0 2 3 (67949432265433) true = box12112_27_gram940_right := by decide +kernel

private def box12112_27_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram940_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b26353825182916281327132613251322130))).map Grid.toRows)
private def box12112_27_gram941_run0 : Option (Grid 12) := box12112_27_gram941_run0Rows.map Grid.ofRows
private theorem box12112_27_gram941_run0_eq : (box12112_27_gram940_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b26353825182916281327132613251322130)) = box12112_27_gram941_run0 := by decide +kernel

private theorem box12112_27_gram941_run : box12112_27_gram940_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b26353825182916281327132613251322130) = box12112_27_gram941_run0 :=
  box12112_27_gram941_run0_eq

def box12112_27_gram941 : Tree 12 := .close 14 0x21b7b1a5a1947283b563b26353825182916281327132613251322130
private theorem box12112_27_gram941_checked : box12112_27_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram940_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram941_run (by decide +kernel)

private def box12112_27_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram940_right.bind (run row12112Orientation.signs 15 0x825151bab1a5a1949183b56353825182b37293626532b132813251322130))).map Grid.toRows)
private def box12112_27_gram942_run0 : Option (Grid 12) := box12112_27_gram942_run0Rows.map Grid.ofRows
private theorem box12112_27_gram942_run0_eq : (box12112_27_gram940_right.bind (run row12112Orientation.signs 15 0x825151bab1a5a1949183b56353825182b37293626532b132813251322130)) = box12112_27_gram942_run0 := by decide +kernel

private theorem box12112_27_gram942_run : box12112_27_gram940_right.bind (run row12112Orientation.signs 15 0x825151bab1a5a1949183b56353825182b37293626532b132813251322130) = box12112_27_gram942_run0 :=
  box12112_27_gram942_run0_eq

def box12112_27_gram942 : Tree 12 := .close 15 0x825151bab1a5a1949183b56353825182b37293626532b132813251322130
private theorem box12112_27_gram942_checked : box12112_27_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram940_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram942_run (by decide +kernel)

def box12112_27_gram940 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263918281329286b376768372838163863272857563865265325382 2 3 (67949432265433) box12112_27_gram941 box12112_27_gram942
private theorem box12112_27_gram940_checked : box12112_27_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram939_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram940_run box12112_27_gram940_left_eq box12112_27_gram940_right_eq box12112_27_gram941_checked box12112_27_gram942_checked

private def box12112_27_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram939_right.bind (run row12112Orientation.signs 32 0xb241b421b45054964296b1a5b563b263b06360825082b1325132648140816451b3875496958653868465a194b873b863b263806391826082653281325132503253869286b3767683816365828632))).map Grid.toRows)
private def box12112_27_gram943_run0 : Option (Grid 12) := box12112_27_gram943_run0Rows.map Grid.ofRows
private theorem box12112_27_gram943_run0_eq : (box12112_27_gram939_right.bind (run row12112Orientation.signs 32 0xb241b421b45054964296b1a5b563b263b06360825082b1325132648140816451b3875496958653868465a194b873b863b263806391826082653281325132503253869286b3767683816365828632)) = box12112_27_gram943_run0 := by decide +kernel

private def box12112_27_gram943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram943_run0.bind (run row12112Orientation.signs 7 0xb241b421b45054964296b1a5b563))).map Grid.toRows)
private def box12112_27_gram943_run32 : Option (Grid 12) := box12112_27_gram943_run32Rows.map Grid.ofRows
private theorem box12112_27_gram943_run32_eq : (box12112_27_gram943_run0.bind (run row12112Orientation.signs 7 0xb241b421b45054964296b1a5b563)) = box12112_27_gram943_run32 := by decide +kernel

private theorem box12112_27_gram943_run : box12112_27_gram939_right.bind (run row12112Orientation.signs 39 0xb241b421b45054964296b1a5b563b263b06360825082b1325132648140816451b3875496958653868465a194b873b863b263806391826082653281325132503253869286b3767683816365828632) = box12112_27_gram943_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb241b421b45054964296b1a5b563b263b06360825082b1325132648140816451b3875496958653868465a194b873b863b263806391826082653281325132503253869286b3767683816365828632 box12112_27_gram943_run0_eq (box12112_27_gram943_run32_eq)

def box12112_27_gram943 : Tree 12 := .close 39 0xb241b421b45054964296b1a5b563b263b06360825082b1325132648140816451b3875496958653868465a194b873b863b263806391826082653281325132503253869286b3767683816365828632
private theorem box12112_27_gram943_checked : box12112_27_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram939_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram943_run (by decide +kernel)

def box12112_27_gram939 : Tree 12 := .split 3 0x768386526532 2 8 (-107299416468304) box12112_27_gram940 box12112_27_gram943
private theorem box12112_27_gram939_checked : box12112_27_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram933_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram939_run box12112_27_gram939_left_eq box12112_27_gram939_right_eq box12112_27_gram940_checked box12112_27_gram943_checked

def box12112_27_gram933 : Tree 12 := .split 5 0xb1628652653261322130 3 6 (32307654408944) box12112_27_gram934 box12112_27_gram939
private theorem box12112_27_gram933_checked : box12112_27_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram932_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram933_run box12112_27_gram933_left_eq box12112_27_gram933_right_eq box12112_27_gram934_checked box12112_27_gram939_checked

private def box12112_27_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram932_right.bind (run row12112Orientation.signs 7 0x9271752172834253513272302130))).map Grid.toRows)
private def box12112_27_gram944_run0 : Option (Grid 12) := box12112_27_gram944_run0Rows.map Grid.ofRows
private theorem box12112_27_gram944_run0_eq : (box12112_27_gram932_right.bind (run row12112Orientation.signs 7 0x9271752172834253513272302130)) = box12112_27_gram944_run0 := by decide +kernel

private theorem box12112_27_gram944_run : box12112_27_gram932_right.bind (run row12112Orientation.signs 7 0x9271752172834253513272302130) = box12112_27_gram944_run0 :=
  box12112_27_gram944_run0_eq

private def box12112_27_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram944_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram944_left : Option (Grid 12) := box12112_27_gram944_leftRows.map Grid.ofRows
private theorem box12112_27_gram944_left_eq : splitChild? row12112Orientation.signs box12112_27_gram944_run0 0 0 3 6 (32307654408944) false = box12112_27_gram944_left := by decide +kernel

private def box12112_27_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram944_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram944_right : Option (Grid 12) := box12112_27_gram944_rightRows.map Grid.ofRows
private theorem box12112_27_gram944_right_eq : splitChild? row12112Orientation.signs box12112_27_gram944_run0 0 0 3 6 (32307654408944) true = box12112_27_gram944_right := by decide +kernel

private def box12112_27_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram944_left.bind (run row12112Orientation.signs 4 0x8673936290626032))).map Grid.toRows)
private def box12112_27_gram945_run0 : Option (Grid 12) := box12112_27_gram945_run0Rows.map Grid.ofRows
private theorem box12112_27_gram945_run0_eq : (box12112_27_gram944_left.bind (run row12112Orientation.signs 4 0x8673936290626032)) = box12112_27_gram945_run0 := by decide +kernel

private theorem box12112_27_gram945_run : box12112_27_gram944_left.bind (run row12112Orientation.signs 4 0x8673936290626032) = box12112_27_gram945_run0 :=
  box12112_27_gram945_run0_eq

private def box12112_27_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram945_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram945_left : Option (Grid 12) := box12112_27_gram945_leftRows.map Grid.ofRows
private theorem box12112_27_gram945_left_eq : splitChild? row12112Orientation.signs box12112_27_gram945_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram945_left := by decide +kernel

private def box12112_27_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram945_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram945_right : Option (Grid 12) := box12112_27_gram945_rightRows.map Grid.ofRows
private theorem box12112_27_gram945_right_eq : splitChild? row12112Orientation.signs box12112_27_gram945_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram945_right := by decide +kernel

private def box12112_27_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram945_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132))).map Grid.toRows)
private def box12112_27_gram946_run0 : Option (Grid 12) := box12112_27_gram946_run0Rows.map Grid.ofRows
private theorem box12112_27_gram946_run0_eq : (box12112_27_gram945_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132)) = box12112_27_gram946_run0 := by decide +kernel

private theorem box12112_27_gram946_run : box12112_27_gram945_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132) = box12112_27_gram946_run0 :=
  box12112_27_gram946_run0_eq

private def box12112_27_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram946_run0 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram946_left : Option (Grid 12) := box12112_27_gram946_leftRows.map Grid.ofRows
private theorem box12112_27_gram946_left_eq : splitChild? row12112Orientation.signs box12112_27_gram946_run0 0 0 2 3 (83837171276325) false = box12112_27_gram946_left := by decide +kernel

private def box12112_27_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram946_run0 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram946_right : Option (Grid 12) := box12112_27_gram946_rightRows.map Grid.ofRows
private theorem box12112_27_gram946_right_eq : splitChild? row12112Orientation.signs box12112_27_gram946_run0 0 0 2 3 (83837171276325) true = box12112_27_gram946_right := by decide +kernel

private def box12112_27_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram946_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391936292717285728391839362815281326132513292712130))).map Grid.toRows)
private def box12112_27_gram947_run0 : Option (Grid 12) := box12112_27_gram947_run0Rows.map Grid.ofRows
private theorem box12112_27_gram947_run0_eq : (box12112_27_gram946_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391936292717285728391839362815281326132513292712130)) = box12112_27_gram947_run0 := by decide +kernel

private theorem box12112_27_gram947_run : box12112_27_gram946_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391936292717285728391839362815281326132513292712130) = box12112_27_gram947_run0 :=
  box12112_27_gram947_run0_eq

def box12112_27_gram947 : Tree 12 := .close 18 0x619464304031432142104391936292717285728391839362815281326132513292712130
private theorem box12112_27_gram947_checked : box12112_27_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram946_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram947_run (by decide +kernel)

private def box12112_27_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram946_right.bind (run row12112Orientation.signs 20 0x61988196819391838692938293629271928672857521869072839183906286328132613260322130))).map Grid.toRows)
private def box12112_27_gram948_run0 : Option (Grid 12) := box12112_27_gram948_run0Rows.map Grid.ofRows
private theorem box12112_27_gram948_run0_eq : (box12112_27_gram946_right.bind (run row12112Orientation.signs 20 0x61988196819391838692938293629271928672857521869072839183906286328132613260322130)) = box12112_27_gram948_run0 := by decide +kernel

private theorem box12112_27_gram948_run : box12112_27_gram946_right.bind (run row12112Orientation.signs 20 0x61988196819391838692938293629271928672857521869072839183906286328132613260322130) = box12112_27_gram948_run0 :=
  box12112_27_gram948_run0_eq

def box12112_27_gram948 : Tree 12 := .close 20 0x61988196819391838692938293629271928672857521869072839183906286328132613260322130
private theorem box12112_27_gram948_checked : box12112_27_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram946_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram948_run (by decide +kernel)

def box12112_27_gram946 : Tree 12 := .split 6 0x907170637683918386328132 2 3 (83837171276325) box12112_27_gram947 box12112_27_gram948
private theorem box12112_27_gram946_checked : box12112_27_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram945_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram946_run box12112_27_gram946_left_eq box12112_27_gram946_right_eq box12112_27_gram947_checked box12112_27_gram948_checked

private def box12112_27_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram945_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_27_gram949_run0 : Option (Grid 12) := box12112_27_gram949_run0Rows.map Grid.ofRows
private theorem box12112_27_gram949_run0_eq : (box12112_27_gram945_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_27_gram949_run0 := by decide +kernel

private theorem box12112_27_gram949_run : box12112_27_gram945_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_27_gram949_run0 :=
  box12112_27_gram949_run0_eq

private def box12112_27_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram949_run0 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram949_left : Option (Grid 12) := box12112_27_gram949_leftRows.map Grid.ofRows
private theorem box12112_27_gram949_left_eq : splitChild? row12112Orientation.signs box12112_27_gram949_run0 0 0 2 3 (83837171276325) false = box12112_27_gram949_left := by decide +kernel

private def box12112_27_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram949_run0 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram949_right : Option (Grid 12) := box12112_27_gram949_rightRows.map Grid.ofRows
private theorem box12112_27_gram949_right_eq : splitChild? row12112Orientation.signs box12112_27_gram949_run0 0 0 2 3 (83837171276325) true = box12112_27_gram949_right := by decide +kernel

private def box12112_27_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram949_left.bind (run row12112Orientation.signs 32 0x214343b2435242b154614251532151ba5496b1a5b563b2639582b372b17292715461b2635182b372653281327132a19472839183b263b16353829362815281326132513292712130))).map Grid.toRows)
private def box12112_27_gram950_run0 : Option (Grid 12) := box12112_27_gram950_run0Rows.map Grid.ofRows
private theorem box12112_27_gram950_run0_eq : (box12112_27_gram949_left.bind (run row12112Orientation.signs 32 0x214343b2435242b154614251532151ba5496b1a5b563b2639582b372b17292715461b2635182b372653281327132a19472839183b263b16353829362815281326132513292712130)) = box12112_27_gram950_run0 := by decide +kernel

private def box12112_27_gram950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram950_run0.bind (run row12112Orientation.signs 4 0x214343b2435242b1))).map Grid.toRows)
private def box12112_27_gram950_run32 : Option (Grid 12) := box12112_27_gram950_run32Rows.map Grid.ofRows
private theorem box12112_27_gram950_run32_eq : (box12112_27_gram950_run0.bind (run row12112Orientation.signs 4 0x214343b2435242b1)) = box12112_27_gram950_run32 := by decide +kernel

private theorem box12112_27_gram950_run : box12112_27_gram949_left.bind (run row12112Orientation.signs 36 0x214343b2435242b154614251532151ba5496b1a5b563b2639582b372b17292715461b2635182b372653281327132a19472839183b263b16353829362815281326132513292712130) = box12112_27_gram950_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x214343b2435242b154614251532151ba5496b1a5b563b2639582b372b17292715461b2635182b372653281327132a19472839183b263b16353829362815281326132513292712130 box12112_27_gram950_run0_eq (box12112_27_gram950_run32_eq)

def box12112_27_gram950 : Tree 12 := .close 36 0x214343b2435242b154614251532151ba5496b1a5b563b2639582b372b17292715461b2635182b372653281327132a19472839183b263b16353829362815281326132513292712130
private theorem box12112_27_gram950_checked : box12112_27_gram950.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram949_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram950_run (by decide +kernel)

private def box12112_27_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram949_right.bind (run row12112Orientation.signs 9 0x907170637632728391838132513260322130))).map Grid.toRows)
private def box12112_27_gram951_run0 : Option (Grid 12) := box12112_27_gram951_run0Rows.map Grid.ofRows
private theorem box12112_27_gram951_run0_eq : (box12112_27_gram949_right.bind (run row12112Orientation.signs 9 0x907170637632728391838132513260322130)) = box12112_27_gram951_run0 := by decide +kernel

private theorem box12112_27_gram951_run : box12112_27_gram949_right.bind (run row12112Orientation.signs 9 0x907170637632728391838132513260322130) = box12112_27_gram951_run0 :=
  box12112_27_gram951_run0_eq

private def box12112_27_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram951_run0 0 0 3 6 (26419243361390) false).map Grid.toRows)
private def box12112_27_gram951_left : Option (Grid 12) := box12112_27_gram951_leftRows.map Grid.ofRows
private theorem box12112_27_gram951_left_eq : splitChild? row12112Orientation.signs box12112_27_gram951_run0 0 0 3 6 (26419243361390) false = box12112_27_gram951_left := by decide +kernel

private def box12112_27_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram951_run0 0 0 3 6 (26419243361390) true).map Grid.toRows)
private def box12112_27_gram951_right : Option (Grid 12) := box12112_27_gram951_rightRows.map Grid.ofRows
private theorem box12112_27_gram951_right_eq : splitChild? row12112Orientation.signs box12112_27_gram951_run0 0 0 3 6 (26419243361390) true = box12112_27_gram951_right := by decide +kernel

private def box12112_27_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram951_left.bind (run row12112Orientation.signs 32 0xb241b4214210b1a4a194b2634063b172b43240314321421043914031b372936243919271425172837183b2637263936281329271b37676839183718381639362863292718690b163906261326032))).map Grid.toRows)
private def box12112_27_gram952_run0 : Option (Grid 12) := box12112_27_gram952_run0Rows.map Grid.ofRows
private theorem box12112_27_gram952_run0_eq : (box12112_27_gram951_left.bind (run row12112Orientation.signs 32 0xb241b4214210b1a4a194b2634063b172b43240314321421043914031b372936243919271425172837183b2637263936281329271b37676839183718381639362863292718690b163906261326032)) = box12112_27_gram952_run0 := by decide +kernel

private def box12112_27_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram952_run0.bind (run row12112Orientation.signs 7 0xb241b4214210b1a4a194b2634063))).map Grid.toRows)
private def box12112_27_gram952_run32 : Option (Grid 12) := box12112_27_gram952_run32Rows.map Grid.ofRows
private theorem box12112_27_gram952_run32_eq : (box12112_27_gram952_run0.bind (run row12112Orientation.signs 7 0xb241b4214210b1a4a194b2634063)) = box12112_27_gram952_run32 := by decide +kernel

private theorem box12112_27_gram952_run : box12112_27_gram951_left.bind (run row12112Orientation.signs 39 0xb241b4214210b1a4a194b2634063b172b43240314321421043914031b372936243919271425172837183b2637263936281329271b37676839183718381639362863292718690b163906261326032) = box12112_27_gram952_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb241b4214210b1a4a194b2634063b172b43240314321421043914031b372936243919271425172837183b2637263936281329271b37676839183718381639362863292718690b163906261326032 box12112_27_gram952_run0_eq (box12112_27_gram952_run32_eq)

def box12112_27_gram952 : Tree 12 := .close 39 0xb241b4214210b1a4a194b2634063b172b43240314321421043914031b372936243919271425172837183b2637263936281329271b37676839183718381639362863292718690b163906261326032
private theorem box12112_27_gram952_checked : box12112_27_gram952.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram951_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram952_run (by decide +kernel)

private def box12112_27_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram951_right.bind (run row12112Orientation.signs 32 0xb241b4214210b2634063b372b172b432403143214210b263b372439142517283b263936292717280b160b37676839183718381638063936286328690927190717063906261326032))).map Grid.toRows)
private def box12112_27_gram953_run0 : Option (Grid 12) := box12112_27_gram953_run0Rows.map Grid.ofRows
private theorem box12112_27_gram953_run0_eq : (box12112_27_gram951_right.bind (run row12112Orientation.signs 32 0xb241b4214210b2634063b372b172b432403143214210b263b372439142517283b263936292717280b160b37676839183718381638063936286328690927190717063906261326032)) = box12112_27_gram953_run0 := by decide +kernel

private def box12112_27_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram953_run0.bind (run row12112Orientation.signs 4 0xb241b4214210b263))).map Grid.toRows)
private def box12112_27_gram953_run32 : Option (Grid 12) := box12112_27_gram953_run32Rows.map Grid.ofRows
private theorem box12112_27_gram953_run32_eq : (box12112_27_gram953_run0.bind (run row12112Orientation.signs 4 0xb241b4214210b263)) = box12112_27_gram953_run32 := by decide +kernel

private theorem box12112_27_gram953_run : box12112_27_gram951_right.bind (run row12112Orientation.signs 36 0xb241b4214210b2634063b372b172b432403143214210b263b372439142517283b263936292717280b160b37676839183718381638063936286328690927190717063906261326032) = box12112_27_gram953_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb241b4214210b2634063b372b172b432403143214210b263b372439142517283b263936292717280b160b37676839183718381638063936286328690927190717063906261326032 box12112_27_gram953_run0_eq (box12112_27_gram953_run32_eq)

def box12112_27_gram953 : Tree 12 := .close 36 0xb241b4214210b2634063b372b172b432403143214210b263b372439142517283b263936292717280b160b37676839183718381638063936286328690927190717063906261326032
private theorem box12112_27_gram953_checked : box12112_27_gram953.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram951_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram953_run (by decide +kernel)

def box12112_27_gram951 : Tree 12 := .split 9 0x907170637632728391838132513260322130 3 6 (26419243361390) box12112_27_gram952 box12112_27_gram953
private theorem box12112_27_gram951_checked : box12112_27_gram951.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram949_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram951_run box12112_27_gram951_left_eq box12112_27_gram951_right_eq box12112_27_gram952_checked box12112_27_gram953_checked

def box12112_27_gram949 : Tree 12 := .split 1 0x7285 2 3 (83837171276325) box12112_27_gram950 box12112_27_gram951
private theorem box12112_27_gram949_checked : box12112_27_gram949.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram945_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram949_run box12112_27_gram949_left_eq box12112_27_gram949_right_eq box12112_27_gram950_checked box12112_27_gram951_checked

def box12112_27_gram945 : Tree 12 := .split 4 0x8673936290626032 2 8 (-107299416468304) box12112_27_gram946 box12112_27_gram949
private theorem box12112_27_gram945_checked : box12112_27_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram944_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram945_run box12112_27_gram945_left_eq box12112_27_gram945_right_eq box12112_27_gram946_checked box12112_27_gram949_checked

private def box12112_27_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram944_right.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_27_gram954_run0 : Option (Grid 12) := box12112_27_gram954_run0Rows.map Grid.ofRows
private theorem box12112_27_gram954_run0_eq : (box12112_27_gram944_right.bind (run row12112Orientation.signs 1 0x9362)) = box12112_27_gram954_run0 := by decide +kernel

private theorem box12112_27_gram954_run : box12112_27_gram944_right.bind (run row12112Orientation.signs 1 0x9362) = box12112_27_gram954_run0 :=
  box12112_27_gram954_run0_eq

private def box12112_27_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram954_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram954_left : Option (Grid 12) := box12112_27_gram954_leftRows.map Grid.ofRows
private theorem box12112_27_gram954_left_eq : splitChild? row12112Orientation.signs box12112_27_gram954_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram954_left := by decide +kernel

private def box12112_27_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram954_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram954_right : Option (Grid 12) := box12112_27_gram954_rightRows.map Grid.ofRows
private theorem box12112_27_gram954_right_eq : splitChild? row12112Orientation.signs box12112_27_gram954_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram954_right := by decide +kernel

private def box12112_27_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram954_left.bind (run row12112Orientation.signs 3 0x728391838132))).map Grid.toRows)
private def box12112_27_gram955_run0 : Option (Grid 12) := box12112_27_gram955_run0Rows.map Grid.ofRows
private theorem box12112_27_gram955_run0_eq : (box12112_27_gram954_left.bind (run row12112Orientation.signs 3 0x728391838132)) = box12112_27_gram955_run0 := by decide +kernel

private theorem box12112_27_gram955_run : box12112_27_gram954_left.bind (run row12112Orientation.signs 3 0x728391838132) = box12112_27_gram955_run0 :=
  box12112_27_gram955_run0_eq

private def box12112_27_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram955_run0 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram955_left : Option (Grid 12) := box12112_27_gram955_leftRows.map Grid.ofRows
private theorem box12112_27_gram955_left_eq : splitChild? row12112Orientation.signs box12112_27_gram955_run0 0 0 2 3 (83837171276325) false = box12112_27_gram955_left := by decide +kernel

private def box12112_27_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram955_run0 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram955_right : Option (Grid 12) := box12112_27_gram955_rightRows.map Grid.ofRows
private theorem box12112_27_gram955_right_eq : splitChild? row12112Orientation.signs box12112_27_gram955_run0 0 0 2 3 (83837171276325) true = box12112_27_gram955_right := by decide +kernel

private def box12112_27_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram955_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130))).map Grid.toRows)
private def box12112_27_gram956_run0 : Option (Grid 12) := box12112_27_gram956_run0Rows.map Grid.ofRows
private theorem box12112_27_gram956_run0_eq : (box12112_27_gram955_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130)) = box12112_27_gram956_run0 := by decide +kernel

private theorem box12112_27_gram956_run : box12112_27_gram955_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130) = box12112_27_gram956_run0 :=
  box12112_27_gram956_run0_eq

def box12112_27_gram956 : Tree 12 := .close 15 0x619464304031432143914210918393628152813261325132603292712130
private theorem box12112_27_gram956_checked : box12112_27_gram956.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram955_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram956_run (by decide +kernel)

private def box12112_27_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram955_right.bind (run row12112Orientation.signs 14 0x61946430403143214391425142109183936281326132513260329271))).map Grid.toRows)
private def box12112_27_gram957_run0 : Option (Grid 12) := box12112_27_gram957_run0Rows.map Grid.ofRows
private theorem box12112_27_gram957_run0_eq : (box12112_27_gram955_right.bind (run row12112Orientation.signs 14 0x61946430403143214391425142109183936281326132513260329271)) = box12112_27_gram957_run0 := by decide +kernel

private theorem box12112_27_gram957_run : box12112_27_gram955_right.bind (run row12112Orientation.signs 14 0x61946430403143214391425142109183936281326132513260329271) = box12112_27_gram957_run0 :=
  box12112_27_gram957_run0_eq

def box12112_27_gram957 : Tree 12 := .close 14 0x61946430403143214391425142109183936281326132513260329271
private theorem box12112_27_gram957_checked : box12112_27_gram957.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram955_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram957_run (by decide +kernel)

def box12112_27_gram955 : Tree 12 := .split 3 0x728391838132 2 3 (83837171276325) box12112_27_gram956 box12112_27_gram957
private theorem box12112_27_gram955_checked : box12112_27_gram955.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram954_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram955_run box12112_27_gram955_left_eq box12112_27_gram955_right_eq box12112_27_gram956_checked box12112_27_gram957_checked

private theorem box12112_27_gram958_run : box12112_27_gram954_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram954_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram954_right

private def box12112_27_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram954_right 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram958_left : Option (Grid 12) := box12112_27_gram958_leftRows.map Grid.ofRows
private theorem box12112_27_gram958_left_eq : splitChild? row12112Orientation.signs box12112_27_gram954_right 0 0 2 3 (83837171276325) false = box12112_27_gram958_left := by decide +kernel

private def box12112_27_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram954_right 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram958_right : Option (Grid 12) := box12112_27_gram958_rightRows.map Grid.ofRows
private theorem box12112_27_gram958_right_eq : splitChild? row12112Orientation.signs box12112_27_gram954_right 0 0 2 3 (83837171276325) true = box12112_27_gram958_right := by decide +kernel

private def box12112_27_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram958_left.bind (run row12112Orientation.signs 17 0x61946481645154969586918251828632653281325382865281526532613251322130))).map Grid.toRows)
private def box12112_27_gram959_run0 : Option (Grid 12) := box12112_27_gram959_run0Rows.map Grid.ofRows
private theorem box12112_27_gram959_run0_eq : (box12112_27_gram958_left.bind (run row12112Orientation.signs 17 0x61946481645154969586918251828632653281325382865281526532613251322130)) = box12112_27_gram959_run0 := by decide +kernel

private theorem box12112_27_gram959_run : box12112_27_gram958_left.bind (run row12112Orientation.signs 17 0x61946481645154969586918251828632653281325382865281526532613251322130) = box12112_27_gram959_run0 :=
  box12112_27_gram959_run0_eq

def box12112_27_gram959 : Tree 12 := .close 17 0x61946481645154969586918251828632653281325382865281526532613251322130
private theorem box12112_27_gram959_checked : box12112_27_gram959.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram958_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram959_run (by decide +kernel)

private def box12112_27_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram958_right.bind (run row12112Orientation.signs 5 0x42518132513292712130))).map Grid.toRows)
private def box12112_27_gram960_run0 : Option (Grid 12) := box12112_27_gram960_run0Rows.map Grid.ofRows
private theorem box12112_27_gram960_run0_eq : (box12112_27_gram958_right.bind (run row12112Orientation.signs 5 0x42518132513292712130)) = box12112_27_gram960_run0 := by decide +kernel

private theorem box12112_27_gram960_run : box12112_27_gram958_right.bind (run row12112Orientation.signs 5 0x42518132513292712130) = box12112_27_gram960_run0 :=
  box12112_27_gram960_run0_eq

private def box12112_27_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram960_run0 0 0 3 6 (38196065456498) false).map Grid.toRows)
private def box12112_27_gram960_left : Option (Grid 12) := box12112_27_gram960_leftRows.map Grid.ofRows
private theorem box12112_27_gram960_left_eq : splitChild? row12112Orientation.signs box12112_27_gram960_run0 0 0 3 6 (38196065456498) false = box12112_27_gram960_left := by decide +kernel

private def box12112_27_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram960_run0 0 0 3 6 (38196065456498) true).map Grid.toRows)
private def box12112_27_gram960_right : Option (Grid 12) := box12112_27_gram960_rightRows.map Grid.ofRows
private theorem box12112_27_gram960_right_eq : splitChild? row12112Orientation.signs box12112_27_gram960_run0 0 0 3 6 (38196065456498) true = box12112_27_gram960_right := by decide +kernel

private def box12112_27_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram960_left.bind (run row12112Orientation.signs 23 0x61946430432142104391403191838163439186908063869090717063936292617683918393629062863261326032))).map Grid.toRows)
private def box12112_27_gram961_run0 : Option (Grid 12) := box12112_27_gram961_run0Rows.map Grid.ofRows
private theorem box12112_27_gram961_run0_eq : (box12112_27_gram960_left.bind (run row12112Orientation.signs 23 0x61946430432142104391403191838163439186908063869090717063936292617683918393629062863261326032)) = box12112_27_gram961_run0 := by decide +kernel

private theorem box12112_27_gram961_run : box12112_27_gram960_left.bind (run row12112Orientation.signs 23 0x61946430432142104391403191838163439186908063869090717063936292617683918393629062863261326032) = box12112_27_gram961_run0 :=
  box12112_27_gram961_run0_eq

def box12112_27_gram961 : Tree 12 := .close 23 0x61946430432142104391403191838163439186908063869090717063936292617683918393629062863261326032
private theorem box12112_27_gram961_checked : box12112_27_gram961.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram960_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram961_run (by decide +kernel)

private def box12112_27_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram960_right.bind (run row12112Orientation.signs 16 0x4031439191838163869090717063936292617683918393629062865261326032))).map Grid.toRows)
private def box12112_27_gram962_run0 : Option (Grid 12) := box12112_27_gram962_run0Rows.map Grid.ofRows
private theorem box12112_27_gram962_run0_eq : (box12112_27_gram960_right.bind (run row12112Orientation.signs 16 0x4031439191838163869090717063936292617683918393629062865261326032)) = box12112_27_gram962_run0 := by decide +kernel

private theorem box12112_27_gram962_run : box12112_27_gram960_right.bind (run row12112Orientation.signs 16 0x4031439191838163869090717063936292617683918393629062865261326032) = box12112_27_gram962_run0 :=
  box12112_27_gram962_run0_eq

private def box12112_27_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram962_run0 0 0 2 8 (-101651607059011) false).map Grid.toRows)
private def box12112_27_gram962_left : Option (Grid 12) := box12112_27_gram962_leftRows.map Grid.ofRows
private theorem box12112_27_gram962_left_eq : splitChild? row12112Orientation.signs box12112_27_gram962_run0 0 0 2 8 (-101651607059011) false = box12112_27_gram962_left := by decide +kernel

private def box12112_27_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram962_run0 0 0 2 8 (-101651607059011) true).map Grid.toRows)
private def box12112_27_gram962_right : Option (Grid 12) := box12112_27_gram962_rightRows.map Grid.ofRows
private theorem box12112_27_gram962_right_eq : splitChild? row12112Orientation.signs box12112_27_gram962_run0 0 0 2 8 (-101651607059011) true = box12112_27_gram962_right := by decide +kernel

private def box12112_27_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram962_left.bind (run row12112Orientation.signs 8 0x61946430403143214210439191838132))).map Grid.toRows)
private def box12112_27_gram963_run0 : Option (Grid 12) := box12112_27_gram963_run0Rows.map Grid.ofRows
private theorem box12112_27_gram963_run0_eq : (box12112_27_gram962_left.bind (run row12112Orientation.signs 8 0x61946430403143214210439191838132)) = box12112_27_gram963_run0 := by decide +kernel

private theorem box12112_27_gram963_run : box12112_27_gram962_left.bind (run row12112Orientation.signs 8 0x61946430403143214210439191838132) = box12112_27_gram963_run0 :=
  box12112_27_gram963_run0_eq

def box12112_27_gram963 : Tree 12 := .close 8 0x61946430403143214210439191838132
private theorem box12112_27_gram963_checked : box12112_27_gram963.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram962_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram963_run (by decide +kernel)

private def box12112_27_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram962_right.bind (run row12112Orientation.signs 17 0x61848463845381326481546143215120428581638453658253825082863280324210))).map Grid.toRows)
private def box12112_27_gram964_run0 : Option (Grid 12) := box12112_27_gram964_run0Rows.map Grid.ofRows
private theorem box12112_27_gram964_run0_eq : (box12112_27_gram962_right.bind (run row12112Orientation.signs 17 0x61848463845381326481546143215120428581638453658253825082863280324210)) = box12112_27_gram964_run0 := by decide +kernel

private theorem box12112_27_gram964_run : box12112_27_gram962_right.bind (run row12112Orientation.signs 17 0x61848463845381326481546143215120428581638453658253825082863280324210) = box12112_27_gram964_run0 :=
  box12112_27_gram964_run0_eq

def box12112_27_gram964 : Tree 12 := .close 17 0x61848463845381326481546143215120428581638453658253825082863280324210
private theorem box12112_27_gram964_checked : box12112_27_gram964.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram962_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram964_run (by decide +kernel)

def box12112_27_gram962 : Tree 12 := .split 16 0x4031439191838163869090717063936292617683918393629062865261326032 2 8 (-101651607059011) box12112_27_gram963 box12112_27_gram964
private theorem box12112_27_gram962_checked : box12112_27_gram962.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram960_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram962_run box12112_27_gram962_left_eq box12112_27_gram962_right_eq box12112_27_gram963_checked box12112_27_gram964_checked

def box12112_27_gram960 : Tree 12 := .split 5 0x42518132513292712130 3 6 (38196065456498) box12112_27_gram961 box12112_27_gram962
private theorem box12112_27_gram960_checked : box12112_27_gram960.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram958_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram960_run box12112_27_gram960_left_eq box12112_27_gram960_right_eq box12112_27_gram961_checked box12112_27_gram962_checked

def box12112_27_gram958 : Tree 12 := .split 0 0x0 2 3 (83837171276325) box12112_27_gram959 box12112_27_gram960
private theorem box12112_27_gram958_checked : box12112_27_gram958.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram954_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram958_run box12112_27_gram958_left_eq box12112_27_gram958_right_eq box12112_27_gram959_checked box12112_27_gram960_checked

def box12112_27_gram954 : Tree 12 := .split 1 0x9362 2 8 (-107299416468304) box12112_27_gram955 box12112_27_gram958
private theorem box12112_27_gram954_checked : box12112_27_gram954.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram944_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram954_run box12112_27_gram954_left_eq box12112_27_gram954_right_eq box12112_27_gram955_checked box12112_27_gram958_checked

def box12112_27_gram944 : Tree 12 := .split 7 0x9271752172834253513272302130 3 6 (32307654408944) box12112_27_gram945 box12112_27_gram954
private theorem box12112_27_gram944_checked : box12112_27_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram932_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram944_run box12112_27_gram944_left_eq box12112_27_gram944_right_eq box12112_27_gram945_checked box12112_27_gram954_checked

def box12112_27_gram932 : Tree 12 := .split 0 0x0 2 3 (75893301770879) box12112_27_gram933 box12112_27_gram944
private theorem box12112_27_gram932_checked : box12112_27_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram931_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram932_run box12112_27_gram932_left_eq box12112_27_gram932_right_eq box12112_27_gram933_checked box12112_27_gram944_checked

private def box12112_27_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram931_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram965_run0 : Option (Grid 12) := box12112_27_gram965_run0Rows.map Grid.ofRows
private theorem box12112_27_gram965_run0_eq : (box12112_27_gram931_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram965_run0 := by decide +kernel

private theorem box12112_27_gram965_run : box12112_27_gram931_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram965_run0 :=
  box12112_27_gram965_run0_eq

private def box12112_27_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram965_run0 0 0 2 3 (75893301770879) false).map Grid.toRows)
private def box12112_27_gram965_left : Option (Grid 12) := box12112_27_gram965_leftRows.map Grid.ofRows
private theorem box12112_27_gram965_left_eq : splitChild? row12112Orientation.signs box12112_27_gram965_run0 0 0 2 3 (75893301770879) false = box12112_27_gram965_left := by decide +kernel

private def box12112_27_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram965_run0 0 0 2 3 (75893301770879) true).map Grid.toRows)
private def box12112_27_gram965_right : Option (Grid 12) := box12112_27_gram965_rightRows.map Grid.ofRows
private theorem box12112_27_gram965_right_eq : splitChild? row12112Orientation.signs box12112_27_gram965_run0 0 0 2 3 (75893301770879) true = box12112_27_gram965_right := by decide +kernel

private def box12112_27_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram965_left.bind (run row12112Orientation.signs 22 0x8142813242818461425121305496958632865186846582638632653281636382865265328132613251322130))).map Grid.toRows)
private def box12112_27_gram966_run0 : Option (Grid 12) := box12112_27_gram966_run0Rows.map Grid.ofRows
private theorem box12112_27_gram966_run0_eq : (box12112_27_gram965_left.bind (run row12112Orientation.signs 22 0x8142813242818461425121305496958632865186846582638632653281636382865265328132613251322130)) = box12112_27_gram966_run0 := by decide +kernel

private theorem box12112_27_gram966_run : box12112_27_gram965_left.bind (run row12112Orientation.signs 22 0x8142813242818461425121305496958632865186846582638632653281636382865265328132613251322130) = box12112_27_gram966_run0 :=
  box12112_27_gram966_run0_eq

def box12112_27_gram966 : Tree 12 := .close 22 0x8142813242818461425121305496958632865186846582638632653281636382865265328132613251322130
private theorem box12112_27_gram966_checked : box12112_27_gram966.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram965_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram966_run (by decide +kernel)

private def box12112_27_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram965_right.bind (run row12112Orientation.signs 5 0x86526532421053822130))).map Grid.toRows)
private def box12112_27_gram967_run0 : Option (Grid 12) := box12112_27_gram967_run0Rows.map Grid.ofRows
private theorem box12112_27_gram967_run0_eq : (box12112_27_gram965_right.bind (run row12112Orientation.signs 5 0x86526532421053822130)) = box12112_27_gram967_run0 := by decide +kernel

private theorem box12112_27_gram967_run : box12112_27_gram965_right.bind (run row12112Orientation.signs 5 0x86526532421053822130) = box12112_27_gram967_run0 :=
  box12112_27_gram967_run0_eq

private def box12112_27_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram967_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram967_left : Option (Grid 12) := box12112_27_gram967_leftRows.map Grid.ofRows
private theorem box12112_27_gram967_left_eq : splitChild? row12112Orientation.signs box12112_27_gram967_run0 0 0 3 6 (32307654408944) false = box12112_27_gram967_left := by decide +kernel

private def box12112_27_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram967_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram967_right : Option (Grid 12) := box12112_27_gram967_rightRows.map Grid.ofRows
private theorem box12112_27_gram967_right_eq : splitChild? row12112Orientation.signs box12112_27_gram967_run0 0 0 3 6 (32307654408944) true = box12112_27_gram967_right := by decide +kernel

private def box12112_27_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram967_left.bind (run row12112Orientation.signs 3 0x806386326032))).map Grid.toRows)
private def box12112_27_gram968_run0 : Option (Grid 12) := box12112_27_gram968_run0Rows.map Grid.ofRows
private theorem box12112_27_gram968_run0_eq : (box12112_27_gram967_left.bind (run row12112Orientation.signs 3 0x806386326032)) = box12112_27_gram968_run0 := by decide +kernel

private theorem box12112_27_gram968_run : box12112_27_gram967_left.bind (run row12112Orientation.signs 3 0x806386326032) = box12112_27_gram968_run0 :=
  box12112_27_gram968_run0_eq

private def box12112_27_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram968_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram968_left : Option (Grid 12) := box12112_27_gram968_leftRows.map Grid.ofRows
private theorem box12112_27_gram968_left_eq : splitChild? row12112Orientation.signs box12112_27_gram968_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram968_left := by decide +kernel

private def box12112_27_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram968_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram968_right : Option (Grid 12) := box12112_27_gram968_rightRows.map Grid.ofRows
private theorem box12112_27_gram968_right_eq : splitChild? row12112Orientation.signs box12112_27_gram968_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram968_right := by decide +kernel

private theorem box12112_27_gram969_run : box12112_27_gram968_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram968_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram968_left

private def box12112_27_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram968_left 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram969_left : Option (Grid 12) := box12112_27_gram969_leftRows.map Grid.ofRows
private theorem box12112_27_gram969_left_eq : splitChild? row12112Orientation.signs box12112_27_gram968_left 0 0 2 3 (83837171276325) false = box12112_27_gram969_left := by decide +kernel

private def box12112_27_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram968_left 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram969_right : Option (Grid 12) := box12112_27_gram969_rightRows.map Grid.ofRows
private theorem box12112_27_gram969_right_eq : splitChild? row12112Orientation.signs box12112_27_gram968_left 0 0 2 3 (83837171276325) true = box12112_27_gram969_right := by decide +kernel

private def box12112_27_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram969_left.bind (run row12112Orientation.signs 16 0x5432438142818461546142515496958684656582518286328132613251322130))).map Grid.toRows)
private def box12112_27_gram970_run0 : Option (Grid 12) := box12112_27_gram970_run0Rows.map Grid.ofRows
private theorem box12112_27_gram970_run0_eq : (box12112_27_gram969_left.bind (run row12112Orientation.signs 16 0x5432438142818461546142515496958684656582518286328132613251322130)) = box12112_27_gram970_run0 := by decide +kernel

private theorem box12112_27_gram970_run : box12112_27_gram969_left.bind (run row12112Orientation.signs 16 0x5432438142818461546142515496958684656582518286328132613251322130) = box12112_27_gram970_run0 :=
  box12112_27_gram970_run0_eq

def box12112_27_gram970 : Tree 12 := .close 16 0x5432438142818461546142515496958684656582518286328132613251322130
private theorem box12112_27_gram970_checked : box12112_27_gram970.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram969_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram970_run (by decide +kernel)

private def box12112_27_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram969_right.bind (run row12112Orientation.signs 15 0x918484534381846154614310658253829182518281326132513240212130))).map Grid.toRows)
private def box12112_27_gram971_run0 : Option (Grid 12) := box12112_27_gram971_run0Rows.map Grid.ofRows
private theorem box12112_27_gram971_run0_eq : (box12112_27_gram969_right.bind (run row12112Orientation.signs 15 0x918484534381846154614310658253829182518281326132513240212130)) = box12112_27_gram971_run0 := by decide +kernel

private theorem box12112_27_gram971_run : box12112_27_gram969_right.bind (run row12112Orientation.signs 15 0x918484534381846154614310658253829182518281326132513240212130) = box12112_27_gram971_run0 :=
  box12112_27_gram971_run0_eq

def box12112_27_gram971 : Tree 12 := .close 15 0x918484534381846154614310658253829182518281326132513240212130
private theorem box12112_27_gram971_checked : box12112_27_gram971.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram969_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram971_run (by decide +kernel)

def box12112_27_gram969 : Tree 12 := .split 0 0x0 2 3 (83837171276325) box12112_27_gram970 box12112_27_gram971
private theorem box12112_27_gram969_checked : box12112_27_gram969.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram968_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram969_run box12112_27_gram969_left_eq box12112_27_gram969_right_eq box12112_27_gram970_checked box12112_27_gram971_checked

private def box12112_27_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram968_right.bind (run row12112Orientation.signs 17 0x80424281408142518421549695864285846581638063658261825182608286328132))).map Grid.toRows)
private def box12112_27_gram972_run0 : Option (Grid 12) := box12112_27_gram972_run0Rows.map Grid.ofRows
private theorem box12112_27_gram972_run0_eq : (box12112_27_gram968_right.bind (run row12112Orientation.signs 17 0x80424281408142518421549695864285846581638063658261825182608286328132)) = box12112_27_gram972_run0 := by decide +kernel

private theorem box12112_27_gram972_run : box12112_27_gram968_right.bind (run row12112Orientation.signs 17 0x80424281408142518421549695864285846581638063658261825182608286328132) = box12112_27_gram972_run0 :=
  box12112_27_gram972_run0_eq

def box12112_27_gram972 : Tree 12 := .close 17 0x80424281408142518421549695864285846581638063658261825182608286328132
private theorem box12112_27_gram972_checked : box12112_27_gram972.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram968_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram972_run (by decide +kernel)

def box12112_27_gram968 : Tree 12 := .split 3 0x806386326032 2 8 (-84708178831133) box12112_27_gram969 box12112_27_gram972
private theorem box12112_27_gram968_checked : box12112_27_gram968.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram967_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram968_run box12112_27_gram968_left_eq box12112_27_gram968_right_eq box12112_27_gram969_checked box12112_27_gram972_checked

private def box12112_27_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram967_right.bind (run row12112Orientation.signs 20 0xb263b3725132b263b372b263b372b263b372b2767683728372638163863276838652653261326032))).map Grid.toRows)
private def box12112_27_gram973_run0 : Option (Grid 12) := box12112_27_gram973_run0Rows.map Grid.ofRows
private theorem box12112_27_gram973_run0_eq : (box12112_27_gram967_right.bind (run row12112Orientation.signs 20 0xb263b3725132b263b372b263b372b263b372b2767683728372638163863276838652653261326032)) = box12112_27_gram973_run0 := by decide +kernel

private theorem box12112_27_gram973_run : box12112_27_gram967_right.bind (run row12112Orientation.signs 20 0xb263b3725132b263b372b263b372b263b372b2767683728372638163863276838652653261326032) = box12112_27_gram973_run0 :=
  box12112_27_gram973_run0_eq

private def box12112_27_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram973_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram973_left : Option (Grid 12) := box12112_27_gram973_leftRows.map Grid.ofRows
private theorem box12112_27_gram973_left_eq : splitChild? row12112Orientation.signs box12112_27_gram973_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram973_left := by decide +kernel

private def box12112_27_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram973_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram973_right : Option (Grid 12) := box12112_27_gram973_rightRows.map Grid.ofRows
private theorem box12112_27_gram973_right_eq : splitChild? row12112Orientation.signs box12112_27_gram973_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram973_right := by decide +kernel

private def box12112_27_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram973_left.bind (run row12112Orientation.signs 19 0x60434362643242818431403143214310421040814031846543b2425154969586658251828132))).map Grid.toRows)
private def box12112_27_gram974_run0 : Option (Grid 12) := box12112_27_gram974_run0Rows.map Grid.ofRows
private theorem box12112_27_gram974_run0_eq : (box12112_27_gram973_left.bind (run row12112Orientation.signs 19 0x60434362643242818431403143214310421040814031846543b2425154969586658251828132)) = box12112_27_gram974_run0 := by decide +kernel

private theorem box12112_27_gram974_run : box12112_27_gram973_left.bind (run row12112Orientation.signs 19 0x60434362643242818431403143214310421040814031846543b2425154969586658251828132) = box12112_27_gram974_run0 :=
  box12112_27_gram974_run0_eq

def box12112_27_gram974 : Tree 12 := .close 19 0x60434362643242818431403143214310421040814031846543b2425154969586658251828132
private theorem box12112_27_gram974_checked : box12112_27_gram974.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram973_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram974_run (by decide +kernel)

private def box12112_27_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram973_right.bind (run row12112Orientation.signs 13 0x8241842121304298849692863286428584658163658263828632))).map Grid.toRows)
private def box12112_27_gram975_run0 : Option (Grid 12) := box12112_27_gram975_run0Rows.map Grid.ofRows
private theorem box12112_27_gram975_run0_eq : (box12112_27_gram973_right.bind (run row12112Orientation.signs 13 0x8241842121304298849692863286428584658163658263828632)) = box12112_27_gram975_run0 := by decide +kernel

private theorem box12112_27_gram975_run : box12112_27_gram973_right.bind (run row12112Orientation.signs 13 0x8241842121304298849692863286428584658163658263828632) = box12112_27_gram975_run0 :=
  box12112_27_gram975_run0_eq

def box12112_27_gram975 : Tree 12 := .close 13 0x8241842121304298849692863286428584658163658263828632
private theorem box12112_27_gram975_checked : box12112_27_gram975.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram973_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram975_run (by decide +kernel)

def box12112_27_gram973 : Tree 12 := .split 20 0xb263b3725132b263b372b263b372b263b372b2767683728372638163863276838652653261326032 2 8 (-84708178831133) box12112_27_gram974 box12112_27_gram975
private theorem box12112_27_gram973_checked : box12112_27_gram973.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram967_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram973_run box12112_27_gram973_left_eq box12112_27_gram973_right_eq box12112_27_gram974_checked box12112_27_gram975_checked

def box12112_27_gram967 : Tree 12 := .split 5 0x86526532421053822130 3 6 (32307654408944) box12112_27_gram968 box12112_27_gram973
private theorem box12112_27_gram967_checked : box12112_27_gram967.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram965_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram967_run box12112_27_gram967_left_eq box12112_27_gram967_right_eq box12112_27_gram968_checked box12112_27_gram973_checked

def box12112_27_gram965 : Tree 12 := .split 1 0x4285 2 3 (75893301770879) box12112_27_gram966 box12112_27_gram967
private theorem box12112_27_gram965_checked : box12112_27_gram965.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram931_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram965_run box12112_27_gram965_left_eq box12112_27_gram965_right_eq box12112_27_gram966_checked box12112_27_gram967_checked

def box12112_27_gram931 : Tree 12 := .split 4 0x5120506365326032 2 8 (-96003797649718) box12112_27_gram932 box12112_27_gram965
theorem box12112_27_gram931_checked : box12112_27_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram930_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram931_run box12112_27_gram931_left_eq box12112_27_gram931_right_eq box12112_27_gram932_checked box12112_27_gram965_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
