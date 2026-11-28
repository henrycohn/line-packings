module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

/-! # Gram checks for row 11104 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_15_gram18_run : box11104_15_gram4_right.bind (run row11104Orientation.signs 0 0x0) = box11104_15_gram4_right :=
  run_from_zero row11104Orientation.signs 0 box11104_15_gram4_right

private def box11104_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram4_right 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11104_15_gram18_left : Option (Grid 12) := box11104_15_gram18_leftRows.map Grid.ofRows
private theorem box11104_15_gram18_left_eq : splitChild? row11104Orientation.signs box11104_15_gram4_right 0 0 3 4 (48915763228027) false = box11104_15_gram18_left := by decide +kernel

private def box11104_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram4_right 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11104_15_gram18_right : Option (Grid 12) := box11104_15_gram18_rightRows.map Grid.ofRows
private theorem box11104_15_gram18_right_eq : splitChild? row11104Orientation.signs box11104_15_gram4_right 0 0 3 4 (48915763228027) true = box11104_15_gram18_right := by decide +kernel

private def box11104_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram18_left.bind (run row11104Orientation.signs 2 0x65434031))).map Grid.toRows)
private def box11104_15_gram19_run0 : Option (Grid 12) := box11104_15_gram19_run0Rows.map Grid.ofRows
private theorem box11104_15_gram19_run0_eq : (box11104_15_gram18_left.bind (run row11104Orientation.signs 2 0x65434031)) = box11104_15_gram19_run0 := by decide +kernel

private theorem box11104_15_gram19_run : box11104_15_gram18_left.bind (run row11104Orientation.signs 2 0x65434031) = box11104_15_gram19_run0 :=
  box11104_15_gram19_run0_eq

private def box11104_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram19_run0 0 0 3 6 (60249436892162) false).map Grid.toRows)
private def box11104_15_gram19_left : Option (Grid 12) := box11104_15_gram19_leftRows.map Grid.ofRows
private theorem box11104_15_gram19_left_eq : splitChild? row11104Orientation.signs box11104_15_gram19_run0 0 0 3 6 (60249436892162) false = box11104_15_gram19_left := by decide +kernel

private def box11104_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram19_run0 0 0 3 6 (60249436892162) true).map Grid.toRows)
private def box11104_15_gram19_right : Option (Grid 12) := box11104_15_gram19_rightRows.map Grid.ofRows
private theorem box11104_15_gram19_right_eq : splitChild? row11104Orientation.signs box11104_15_gram19_run0 0 0 3 6 (60249436892162) true = box11104_15_gram19_right := by decide +kernel

private def box11104_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram19_left.bind (run row11104Orientation.signs 6 0x756272633260936460436031))).map Grid.toRows)
private def box11104_15_gram20_run0 : Option (Grid 12) := box11104_15_gram20_run0Rows.map Grid.ofRows
private theorem box11104_15_gram20_run0_eq : (box11104_15_gram19_left.bind (run row11104Orientation.signs 6 0x756272633260936460436031)) = box11104_15_gram20_run0 := by decide +kernel

private theorem box11104_15_gram20_run : box11104_15_gram19_left.bind (run row11104Orientation.signs 6 0x756272633260936460436031) = box11104_15_gram20_run0 :=
  box11104_15_gram20_run0_eq

private def box11104_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram20_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11104_15_gram20_left : Option (Grid 12) := box11104_15_gram20_leftRows.map Grid.ofRows
private theorem box11104_15_gram20_left_eq : splitChild? row11104Orientation.signs box11104_15_gram20_run0 0 0 3 4 (39396067590814) false = box11104_15_gram20_left := by decide +kernel

private def box11104_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram20_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11104_15_gram20_right : Option (Grid 12) := box11104_15_gram20_rightRows.map Grid.ofRows
private theorem box11104_15_gram20_right_eq : splitChild? row11104Orientation.signs box11104_15_gram20_run0 0 0 3 4 (39396067590814) true = box11104_15_gram20_right := by decide +kernel

private def box11104_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram20_left.bind (run row11104Orientation.signs 32 0xb075b0657065b5a475a4b483b673b573b07350737563546370636543b4a250626052b3425342b6326532b27154ba53b8b4a5b285b5a475a4b1a4a25482543254a154b483b183b5737563654351435043b342534254bab28575a4a164b5737563824375427521214054ba75a4b584a674b4835463726342635163653232603240a7b9b39797648493819374634063934160317430936491647163706391438143614360434031))).map Grid.toRows)
private def box11104_15_gram21_run0 : Option (Grid 12) := box11104_15_gram21_run0Rows.map Grid.ofRows
private theorem box11104_15_gram21_run0_eq : (box11104_15_gram20_left.bind (run row11104Orientation.signs 32 0xb075b0657065b5a475a4b483b673b573b07350737563546370636543b4a250626052b3425342b6326532b27154ba53b8b4a5b285b5a475a4b1a4a25482543254a154b483b183b5737563654351435043b342534254bab28575a4a164b5737563824375427521214054ba75a4b584a674b4835463726342635163653232603240a7b9b39797648493819374634063934160317430936491647163706391438143614360434031)) = box11104_15_gram21_run0 := by decide +kernel

private def box11104_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram21_run0.bind (run row11104Orientation.signs 32 0xb075b0657065b5a475a4b483b673b573b07350737563546370636543b4a250626052b3425342b6326532b27154ba53b8b4a5b285b5a475a4b1a4a25482543254a154b483b183b5737563654351435043b342534254bab28575a4a164b5737563824375427521))).map Grid.toRows)
private def box11104_15_gram21_run32 : Option (Grid 12) := box11104_15_gram21_run32Rows.map Grid.ofRows
private theorem box11104_15_gram21_run32_eq : (box11104_15_gram21_run0.bind (run row11104Orientation.signs 32 0xb075b0657065b5a475a4b483b673b573b07350737563546370636543b4a250626052b3425342b6326532b27154ba53b8b4a5b285b5a475a4b1a4a25482543254a154b483b183b5737563654351435043b342534254bab28575a4a164b5737563824375427521)) = box11104_15_gram21_run32 := by decide +kernel

private def box11104_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram21_run32.bind (run row11104Orientation.signs 19 0xb075b0657065b5a475a4b483b673b573b07350737563546370636543b4a250626052b3425342))).map Grid.toRows)
private def box11104_15_gram21_run64 : Option (Grid 12) := box11104_15_gram21_run64Rows.map Grid.ofRows
private theorem box11104_15_gram21_run64_eq : (box11104_15_gram21_run32.bind (run row11104Orientation.signs 19 0xb075b0657065b5a475a4b483b673b573b07350737563546370636543b4a250626052b3425342)) = box11104_15_gram21_run64 := by decide +kernel

private theorem box11104_15_gram21_run : box11104_15_gram20_left.bind (run row11104Orientation.signs 83 0xb075b0657065b5a475a4b483b673b573b07350737563546370636543b4a250626052b3425342b6326532b27154ba53b8b4a5b285b5a475a4b1a4a25482543254a154b483b183b5737563654351435043b342534254bab28575a4a164b5737563824375427521214054ba75a4b584a674b4835463726342635163653232603240a7b9b39797648493819374634063934160317430936491647163706391438143614360434031) = box11104_15_gram21_run64 :=
  run_from_eq row11104Orientation.signs 32 51 0xb075b0657065b5a475a4b483b673b573b07350737563546370636543b4a250626052b3425342b6326532b27154ba53b8b4a5b285b5a475a4b1a4a25482543254a154b483b183b5737563654351435043b342534254bab28575a4a164b5737563824375427521214054ba75a4b584a674b4835463726342635163653232603240a7b9b39797648493819374634063934160317430936491647163706391438143614360434031 box11104_15_gram21_run0_eq (run_from_eq row11104Orientation.signs 32 19 0xb075b0657065b5a475a4b483b673b573b07350737563546370636543b4a250626052b3425342b6326532b27154ba53b8b4a5b285b5a475a4b1a4a25482543254a154b483b183b5737563654351435043b342534254bab28575a4a164b5737563824375427521 box11104_15_gram21_run32_eq (box11104_15_gram21_run64_eq))

def box11104_15_gram21 : Tree 12 := .close 83 0xb075b0657065b5a475a4b483b673b573b07350737563546370636543b4a250626052b3425342b6326532b27154ba53b8b4a5b285b5a475a4b1a4a25482543254a154b483b183b5737563654351435043b342534254bab28575a4a164b5737563824375427521214054ba75a4b584a674b4835463726342635163653232603240a7b9b39797648493819374634063934160317430936491647163706391438143614360434031
private theorem box11104_15_gram21_checked : box11104_15_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram21_run (by decide +kernel)

private def box11104_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram20_right.bind (run row11104Orientation.signs 32 0x75a475635463534254bab483b5737563753265327521849032402140a7b9b39775a4976474635463726342635163904380436532903132407430936484934263706361434031))).map Grid.toRows)
private def box11104_15_gram22_run0 : Option (Grid 12) := box11104_15_gram22_run0Rows.map Grid.ofRows
private theorem box11104_15_gram22_run0_eq : (box11104_15_gram20_right.bind (run row11104Orientation.signs 32 0x75a475635463534254bab483b5737563753265327521849032402140a7b9b39775a4976474635463726342635163904380436532903132407430936484934263706361434031)) = box11104_15_gram22_run0 := by decide +kernel

private def box11104_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram22_run0.bind (run row11104Orientation.signs 3 0x75a475635463))).map Grid.toRows)
private def box11104_15_gram22_run32 : Option (Grid 12) := box11104_15_gram22_run32Rows.map Grid.ofRows
private theorem box11104_15_gram22_run32_eq : (box11104_15_gram22_run0.bind (run row11104Orientation.signs 3 0x75a475635463)) = box11104_15_gram22_run32 := by decide +kernel

private theorem box11104_15_gram22_run : box11104_15_gram20_right.bind (run row11104Orientation.signs 35 0x75a475635463534254bab483b5737563753265327521849032402140a7b9b39775a4976474635463726342635163904380436532903132407430936484934263706361434031) = box11104_15_gram22_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0x75a475635463534254bab483b5737563753265327521849032402140a7b9b39775a4976474635463726342635163904380436532903132407430936484934263706361434031 box11104_15_gram22_run0_eq (box11104_15_gram22_run32_eq)

def box11104_15_gram22 : Tree 12 := .close 35 0x75a475635463534254bab483b5737563753265327521849032402140a7b9b39775a4976474635463726342635163904380436532903132407430936484934263706361434031
private theorem box11104_15_gram22_checked : box11104_15_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram22_run (by decide +kernel)

def box11104_15_gram20 : Tree 12 := .split 6 0x756272633260936460436031 3 4 (39396067590814) box11104_15_gram21 box11104_15_gram22
private theorem box11104_15_gram20_checked : box11104_15_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram20_run box11104_15_gram20_left_eq box11104_15_gram20_right_eq box11104_15_gram21_checked box11104_15_gram22_checked

private def box11104_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram19_right.bind (run row11104Orientation.signs 7 0x9031849332609364706360436031))).map Grid.toRows)
private def box11104_15_gram23_run0 : Option (Grid 12) := box11104_15_gram23_run0Rows.map Grid.ofRows
private theorem box11104_15_gram23_run0_eq : (box11104_15_gram19_right.bind (run row11104Orientation.signs 7 0x9031849332609364706360436031)) = box11104_15_gram23_run0 := by decide +kernel

private theorem box11104_15_gram23_run : box11104_15_gram19_right.bind (run row11104Orientation.signs 7 0x9031849332609364706360436031) = box11104_15_gram23_run0 :=
  box11104_15_gram23_run0_eq

private def box11104_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram23_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11104_15_gram23_left : Option (Grid 12) := box11104_15_gram23_leftRows.map Grid.ofRows
private theorem box11104_15_gram23_left_eq : splitChild? row11104Orientation.signs box11104_15_gram23_run0 0 0 3 4 (39396067590814) false = box11104_15_gram23_left := by decide +kernel

private def box11104_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram23_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11104_15_gram23_right : Option (Grid 12) := box11104_15_gram23_rightRows.map Grid.ofRows
private theorem box11104_15_gram23_right_eq : splitChild? row11104Orientation.signs box11104_15_gram23_run0 0 0 3 4 (39396067590814) true = box11104_15_gram23_right := by decide +kernel

private def box11104_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram23_left.bind (run row11104Orientation.signs 27 0x75218790b584b48372635163804365329031326021408493706340637543914390436031b39797649364746371636143604340317430))).map Grid.toRows)
private def box11104_15_gram24_run0 : Option (Grid 12) := box11104_15_gram24_run0Rows.map Grid.ofRows
private theorem box11104_15_gram24_run0_eq : (box11104_15_gram23_left.bind (run row11104Orientation.signs 27 0x75218790b584b48372635163804365329031326021408493706340637543914390436031b39797649364746371636143604340317430)) = box11104_15_gram24_run0 := by decide +kernel

private theorem box11104_15_gram24_run : box11104_15_gram23_left.bind (run row11104Orientation.signs 27 0x75218790b584b48372635163804365329031326021408493706340637543914390436031b39797649364746371636143604340317430) = box11104_15_gram24_run0 :=
  box11104_15_gram24_run0_eq

private def box11104_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram24_run0 0 0 3 6 (65311614381922) false).map Grid.toRows)
private def box11104_15_gram24_left : Option (Grid 12) := box11104_15_gram24_leftRows.map Grid.ofRows
private theorem box11104_15_gram24_left_eq : splitChild? row11104Orientation.signs box11104_15_gram24_run0 0 0 3 6 (65311614381922) false = box11104_15_gram24_left := by decide +kernel

private def box11104_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram24_run0 0 0 3 6 (65311614381922) true).map Grid.toRows)
private def box11104_15_gram24_right : Option (Grid 12) := box11104_15_gram24_rightRows.map Grid.ofRows
private theorem box11104_15_gram24_right_eq : splitChild? row11104Orientation.signs box11104_15_gram24_run0 0 0 3 6 (65311614381922) true = box11104_15_gram24_right := by decide +kernel

private def box11104_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram24_left.bind (run row11104Orientation.signs 32 0x6543653254ba5376b5a475a43254b483b573756354634263654365323260324054bab59775a48493756354634063954365326031326054baa7b9b497b39797649364b57375637463546361436043653260313260))).map Grid.toRows)
private def box11104_15_gram25_run0 : Option (Grid 12) := box11104_15_gram25_run0Rows.map Grid.ofRows
private theorem box11104_15_gram25_run0_eq : (box11104_15_gram24_left.bind (run row11104Orientation.signs 32 0x6543653254ba5376b5a475a43254b483b573756354634263654365323260324054bab59775a48493756354634063954365326031326054baa7b9b497b39797649364b57375637463546361436043653260313260)) = box11104_15_gram25_run0 := by decide +kernel

private def box11104_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram25_run0.bind (run row11104Orientation.signs 10 0x6543653254ba5376b5a475a43254b483b5737563))).map Grid.toRows)
private def box11104_15_gram25_run32 : Option (Grid 12) := box11104_15_gram25_run32Rows.map Grid.ofRows
private theorem box11104_15_gram25_run32_eq : (box11104_15_gram25_run0.bind (run row11104Orientation.signs 10 0x6543653254ba5376b5a475a43254b483b5737563)) = box11104_15_gram25_run32 := by decide +kernel

private theorem box11104_15_gram25_run : box11104_15_gram24_left.bind (run row11104Orientation.signs 42 0x6543653254ba5376b5a475a43254b483b573756354634263654365323260324054bab59775a48493756354634063954365326031326054baa7b9b497b39797649364b57375637463546361436043653260313260) = box11104_15_gram25_run32 :=
  run_from_eq row11104Orientation.signs 32 10 0x6543653254ba5376b5a475a43254b483b573756354634263654365323260324054bab59775a48493756354634063954365326031326054baa7b9b497b39797649364b57375637463546361436043653260313260 box11104_15_gram25_run0_eq (box11104_15_gram25_run32_eq)

def box11104_15_gram25 : Tree 12 := .close 42 0x6543653254ba5376b5a475a43254b483b573756354634263654365323260324054bab59775a48493756354634063954365326031326054baa7b9b497b39797649364b57375637463546361436043653260313260
private theorem box11104_15_gram25_checked : box11104_15_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram25_run (by decide +kernel)

private def box11104_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram24_right.bind (run row11104Orientation.signs 32 0x65305376607575a4507375635463706365435062605253426532326054ba3254b483b57375635463426365436052b3425342653254bab28582543254b483b5737563426365435043b342653254ba75b8b28582543254b483b5738763756354634263864382436532326054ba75b88493b57387637563406365326031879032603240a7b975b8b497b39797649364b5738763756374634263706340638643614360436031))).map Grid.toRows)
private def box11104_15_gram26_run0 : Option (Grid 12) := box11104_15_gram26_run0Rows.map Grid.ofRows
private theorem box11104_15_gram26_run0_eq : (box11104_15_gram24_right.bind (run row11104Orientation.signs 32 0x65305376607575a4507375635463706365435062605253426532326054ba3254b483b57375635463426365436052b3425342653254bab28582543254b483b5737563426365435043b342653254ba75b8b28582543254b483b5738763756354634263864382436532326054ba75b88493b57387637563406365326031879032603240a7b975b8b497b39797649364b5738763756374634263706340638643614360436031)) = box11104_15_gram26_run0 := by decide +kernel

private def box11104_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram26_run0.bind (run row11104Orientation.signs 32 0x65305376607575a4507375635463706365435062605253426532326054ba3254b483b57375635463426365436052b3425342653254bab28582543254b483b5737563426365435043b342653254ba75b8b28582543254b483b57387637563546342638643))).map Grid.toRows)
private def box11104_15_gram26_run32 : Option (Grid 12) := box11104_15_gram26_run32Rows.map Grid.ofRows
private theorem box11104_15_gram26_run32_eq : (box11104_15_gram26_run0.bind (run row11104Orientation.signs 32 0x65305376607575a4507375635463706365435062605253426532326054ba3254b483b57375635463426365436052b3425342653254bab28582543254b483b5737563426365435043b342653254ba75b8b28582543254b483b57387637563546342638643)) = box11104_15_gram26_run32 := by decide +kernel

private def box11104_15_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram26_run32.bind (run row11104Orientation.signs 18 0x65305376607575a4507375635463706365435062605253426532326054ba3254b483b573))).map Grid.toRows)
private def box11104_15_gram26_run64 : Option (Grid 12) := box11104_15_gram26_run64Rows.map Grid.ofRows
private theorem box11104_15_gram26_run64_eq : (box11104_15_gram26_run32.bind (run row11104Orientation.signs 18 0x65305376607575a4507375635463706365435062605253426532326054ba3254b483b573)) = box11104_15_gram26_run64 := by decide +kernel

private theorem box11104_15_gram26_run : box11104_15_gram24_right.bind (run row11104Orientation.signs 82 0x65305376607575a4507375635463706365435062605253426532326054ba3254b483b57375635463426365436052b3425342653254bab28582543254b483b5737563426365435043b342653254ba75b8b28582543254b483b5738763756354634263864382436532326054ba75b88493b57387637563406365326031879032603240a7b975b8b497b39797649364b5738763756374634263706340638643614360436031) = box11104_15_gram26_run64 :=
  run_from_eq row11104Orientation.signs 32 50 0x65305376607575a4507375635463706365435062605253426532326054ba3254b483b57375635463426365436052b3425342653254bab28582543254b483b5737563426365435043b342653254ba75b8b28582543254b483b5738763756354634263864382436532326054ba75b88493b57387637563406365326031879032603240a7b975b8b497b39797649364b5738763756374634263706340638643614360436031 box11104_15_gram26_run0_eq (run_from_eq row11104Orientation.signs 32 18 0x65305376607575a4507375635463706365435062605253426532326054ba3254b483b57375635463426365436052b3425342653254bab28582543254b483b5737563426365435043b342653254ba75b8b28582543254b483b57387637563546342638643 box11104_15_gram26_run32_eq (box11104_15_gram26_run64_eq))

def box11104_15_gram26 : Tree 12 := .close 82 0x65305376607575a4507375635463706365435062605253426532326054ba3254b483b57375635463426365436052b3425342653254bab28582543254b483b5737563426365435043b342653254ba75b8b28582543254b483b5738763756354634263864382436532326054ba75b88493b57387637563406365326031879032603240a7b975b8b497b39797649364b5738763756374634263706340638643614360436031
private theorem box11104_15_gram26_checked : box11104_15_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram26_run (by decide +kernel)

def box11104_15_gram24 : Tree 12 := .split 27 0x75218790b584b48372635163804365329031326021408493706340637543914390436031b39797649364746371636143604340317430 3 6 (65311614381922) box11104_15_gram25 box11104_15_gram26
private theorem box11104_15_gram24_checked : box11104_15_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram24_run box11104_15_gram24_left_eq box11104_15_gram24_right_eq box11104_15_gram25_checked box11104_15_gram26_checked

private def box11104_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram23_right.bind (run row11104Orientation.signs 32 0xa75475635463a753a3425342653254ba5376746575a4a254b5737563546365436532a340324054baa09775a4b483b5737563546342636532a34175218490324021407520a7b9b39775a49764746354637263426390438043504365328490324074309364546342635163706361439043804360434031))).map Grid.toRows)
private def box11104_15_gram27_run0 : Option (Grid 12) := box11104_15_gram27_run0Rows.map Grid.ofRows
private theorem box11104_15_gram27_run0_eq : (box11104_15_gram23_right.bind (run row11104Orientation.signs 32 0xa75475635463a753a3425342653254ba5376746575a4a254b5737563546365436532a340324054baa09775a4b483b5737563546342636532a34175218490324021407520a7b9b39775a49764746354637263426390438043504365328490324074309364546342635163706361439043804360434031)) = box11104_15_gram27_run0 := by decide +kernel

private def box11104_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram27_run0.bind (run row11104Orientation.signs 27 0xa75475635463a753a3425342653254ba5376746575a4a254b5737563546365436532a340324054baa09775a4b483b573756354634263))).map Grid.toRows)
private def box11104_15_gram27_run32 : Option (Grid 12) := box11104_15_gram27_run32Rows.map Grid.ofRows
private theorem box11104_15_gram27_run32_eq : (box11104_15_gram27_run0.bind (run row11104Orientation.signs 27 0xa75475635463a753a3425342653254ba5376746575a4a254b5737563546365436532a340324054baa09775a4b483b573756354634263)) = box11104_15_gram27_run32 := by decide +kernel

private theorem box11104_15_gram27_run : box11104_15_gram23_right.bind (run row11104Orientation.signs 59 0xa75475635463a753a3425342653254ba5376746575a4a254b5737563546365436532a340324054baa09775a4b483b5737563546342636532a34175218490324021407520a7b9b39775a49764746354637263426390438043504365328490324074309364546342635163706361439043804360434031) = box11104_15_gram27_run32 :=
  run_from_eq row11104Orientation.signs 32 27 0xa75475635463a753a3425342653254ba5376746575a4a254b5737563546365436532a340324054baa09775a4b483b5737563546342636532a34175218490324021407520a7b9b39775a49764746354637263426390438043504365328490324074309364546342635163706361439043804360434031 box11104_15_gram27_run0_eq (box11104_15_gram27_run32_eq)

def box11104_15_gram27 : Tree 12 := .close 59 0xa75475635463a753a3425342653254ba5376746575a4a254b5737563546365436532a340324054baa09775a4b483b5737563546342636532a34175218490324021407520a7b9b39775a49764746354637263426390438043504365328490324074309364546342635163706361439043804360434031
private theorem box11104_15_gram27_checked : box11104_15_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram27_run (by decide +kernel)

def box11104_15_gram23 : Tree 12 := .split 7 0x9031849332609364706360436031 3 4 (39396067590814) box11104_15_gram24 box11104_15_gram27
private theorem box11104_15_gram23_checked : box11104_15_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram23_run box11104_15_gram23_left_eq box11104_15_gram23_right_eq box11104_15_gram24_checked box11104_15_gram27_checked

def box11104_15_gram19 : Tree 12 := .split 2 0x65434031 3 6 (60249436892162) box11104_15_gram20 box11104_15_gram23
private theorem box11104_15_gram19_checked : box11104_15_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram19_run box11104_15_gram19_left_eq box11104_15_gram19_right_eq box11104_15_gram20_checked box11104_15_gram23_checked

private def box11104_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram18_right.bind (run row11104Orientation.signs 8 0x90433240743093647063604390414031))).map Grid.toRows)
private def box11104_15_gram28_run0 : Option (Grid 12) := box11104_15_gram28_run0Rows.map Grid.ofRows
private theorem box11104_15_gram28_run0_eq : (box11104_15_gram18_right.bind (run row11104Orientation.signs 8 0x90433240743093647063604390414031)) = box11104_15_gram28_run0 := by decide +kernel

private theorem box11104_15_gram28_run : box11104_15_gram18_right.bind (run row11104Orientation.signs 8 0x90433240743093647063604390414031) = box11104_15_gram28_run0 :=
  box11104_15_gram28_run0_eq

private def box11104_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram28_run0 0 0 3 6 (60249436892162) false).map Grid.toRows)
private def box11104_15_gram28_left : Option (Grid 12) := box11104_15_gram28_leftRows.map Grid.ofRows
private theorem box11104_15_gram28_left_eq : splitChild? row11104Orientation.signs box11104_15_gram28_run0 0 0 3 6 (60249436892162) false = box11104_15_gram28_left := by decide +kernel

private def box11104_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram28_run0 0 0 3 6 (60249436892162) true).map Grid.toRows)
private def box11104_15_gram28_right : Option (Grid 12) := box11104_15_gram28_rightRows.map Grid.ofRows
private theorem box11104_15_gram28_right_eq : splitChild? row11104Orientation.signs box11104_15_gram28_run0 0 0 3 6 (60249436892162) true = box11104_15_gram28_right := by decide +kernel

private def box11104_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram28_left.bind (run row11104Orientation.signs 32 0x75a4849054bab5738043849075a48043849054bab57375a475635463753265323240a7b9b497b39797647463426390438043756265328490324074309364726342637063))).map Grid.toRows)
private def box11104_15_gram29_run0 : Option (Grid 12) := box11104_15_gram29_run0Rows.map Grid.ofRows
private theorem box11104_15_gram29_run0_eq : (box11104_15_gram28_left.bind (run row11104Orientation.signs 32 0x75a4849054bab5738043849075a48043849054bab57375a475635463753265323240a7b9b497b39797647463426390438043756265328490324074309364726342637063)) = box11104_15_gram29_run0 := by decide +kernel

private def box11104_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram29_run0.bind (run row11104Orientation.signs 2 0x75a48490))).map Grid.toRows)
private def box11104_15_gram29_run32 : Option (Grid 12) := box11104_15_gram29_run32Rows.map Grid.ofRows
private theorem box11104_15_gram29_run32_eq : (box11104_15_gram29_run0.bind (run row11104Orientation.signs 2 0x75a48490)) = box11104_15_gram29_run32 := by decide +kernel

private theorem box11104_15_gram29_run : box11104_15_gram28_left.bind (run row11104Orientation.signs 34 0x75a4849054bab5738043849075a48043849054bab57375a475635463753265323240a7b9b497b39797647463426390438043756265328490324074309364726342637063) = box11104_15_gram29_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0x75a4849054bab5738043849075a48043849054bab57375a475635463753265323240a7b9b497b39797647463426390438043756265328490324074309364726342637063 box11104_15_gram29_run0_eq (box11104_15_gram29_run32_eq)

private def box11104_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram29_run32 0 0 3 4 (58435458865239) false).map Grid.toRows)
private def box11104_15_gram29_left : Option (Grid 12) := box11104_15_gram29_leftRows.map Grid.ofRows
private theorem box11104_15_gram29_left_eq : splitChild? row11104Orientation.signs box11104_15_gram29_run32 0 0 3 4 (58435458865239) false = box11104_15_gram29_left := by decide +kernel

private def box11104_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram29_run32 0 0 3 4 (58435458865239) true).map Grid.toRows)
private def box11104_15_gram29_right : Option (Grid 12) := box11104_15_gram29_rightRows.map Grid.ofRows
private theorem box11104_15_gram29_right_eq : splitChild? row11104Orientation.signs box11104_15_gram29_run32 0 0 3 4 (58435458865239) true = box11104_15_gram29_right := by decide +kernel

private def box11104_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram29_left.bind (run row11104Orientation.signs 27 0x5432324054ba537642a575a4a274b483b573756354637263426365328490324054baa7b9b49775a49764746354634263904380434031))).map Grid.toRows)
private def box11104_15_gram30_run0 : Option (Grid 12) := box11104_15_gram30_run0Rows.map Grid.ofRows
private theorem box11104_15_gram30_run0_eq : (box11104_15_gram29_left.bind (run row11104Orientation.signs 27 0x5432324054ba537642a575a4a274b483b573756354637263426365328490324054baa7b9b49775a49764746354634263904380434031)) = box11104_15_gram30_run0 := by decide +kernel

private theorem box11104_15_gram30_run : box11104_15_gram29_left.bind (run row11104Orientation.signs 27 0x5432324054ba537642a575a4a274b483b573756354637263426365328490324054baa7b9b49775a49764746354634263904380434031) = box11104_15_gram30_run0 :=
  box11104_15_gram30_run0_eq

def box11104_15_gram30 : Tree 12 := .close 27 0x5432324054ba537642a575a4a274b483b573756354637263426365328490324054baa7b9b49775a49764746354634263904380434031
private theorem box11104_15_gram30_checked : box11104_15_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram30_run (by decide +kernel)

private def box11104_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram29_right.bind (run row11104Orientation.signs 32 0xa764a6545463a6536543a34253426532a341324054ba537675a4a274a254b483b57375635463426365328490324054baa7b9b497b39775a497649364b573756374635463426390438043653240313240))).map Grid.toRows)
private def box11104_15_gram31_run0 : Option (Grid 12) := box11104_15_gram31_run0Rows.map Grid.ofRows
private theorem box11104_15_gram31_run0_eq : (box11104_15_gram29_right.bind (run row11104Orientation.signs 32 0xa764a6545463a6536543a34253426532a341324054ba537675a4a274a254b483b57375635463426365328490324054baa7b9b497b39775a497649364b573756374635463426390438043653240313240)) = box11104_15_gram31_run0 := by decide +kernel

private def box11104_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram31_run0.bind (run row11104Orientation.signs 8 0xa764a6545463a6536543a34253426532))).map Grid.toRows)
private def box11104_15_gram31_run32 : Option (Grid 12) := box11104_15_gram31_run32Rows.map Grid.ofRows
private theorem box11104_15_gram31_run32_eq : (box11104_15_gram31_run0.bind (run row11104Orientation.signs 8 0xa764a6545463a6536543a34253426532)) = box11104_15_gram31_run32 := by decide +kernel

private theorem box11104_15_gram31_run : box11104_15_gram29_right.bind (run row11104Orientation.signs 40 0xa764a6545463a6536543a34253426532a341324054ba537675a4a274a254b483b57375635463426365328490324054baa7b9b497b39775a497649364b573756374635463426390438043653240313240) = box11104_15_gram31_run32 :=
  run_from_eq row11104Orientation.signs 32 8 0xa764a6545463a6536543a34253426532a341324054ba537675a4a274a254b483b57375635463426365328490324054baa7b9b497b39775a497649364b573756374635463426390438043653240313240 box11104_15_gram31_run0_eq (box11104_15_gram31_run32_eq)

def box11104_15_gram31 : Tree 12 := .close 40 0xa764a6545463a6536543a34253426532a341324054ba537675a4a274a254b483b57375635463426365328490324054baa7b9b497b39775a497649364b573756374635463426390438043653240313240
private theorem box11104_15_gram31_checked : box11104_15_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram31_run (by decide +kernel)

def box11104_15_gram29 : Tree 12 := .split 34 0x75a4849054bab5738043849075a48043849054bab57375a475635463753265323240a7b9b497b39797647463426390438043756265328490324074309364726342637063 3 4 (58435458865239) box11104_15_gram30 box11104_15_gram31
private theorem box11104_15_gram29_checked : box11104_15_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram29_run box11104_15_gram29_left_eq box11104_15_gram29_right_eq box11104_15_gram30_checked box11104_15_gram31_checked

private def box11104_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram28_right.bind (run row11104Orientation.signs 13 0x75218490a7b9b397976474637263516321638043756265328490))).map Grid.toRows)
private def box11104_15_gram32_run0 : Option (Grid 12) := box11104_15_gram32_run0Rows.map Grid.ofRows
private theorem box11104_15_gram32_run0_eq : (box11104_15_gram28_right.bind (run row11104Orientation.signs 13 0x75218490a7b9b397976474637263516321638043756265328490)) = box11104_15_gram32_run0 := by decide +kernel

private theorem box11104_15_gram32_run : box11104_15_gram28_right.bind (run row11104Orientation.signs 13 0x75218490a7b9b397976474637263516321638043756265328490) = box11104_15_gram32_run0 :=
  box11104_15_gram32_run0_eq

private def box11104_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram32_run0 0 0 3 4 (58435458865239) false).map Grid.toRows)
private def box11104_15_gram32_left : Option (Grid 12) := box11104_15_gram32_leftRows.map Grid.ofRows
private theorem box11104_15_gram32_left_eq : splitChild? row11104Orientation.signs box11104_15_gram32_run0 0 0 3 4 (58435458865239) false = box11104_15_gram32_left := by decide +kernel

private def box11104_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram32_run0 0 0 3 4 (58435458865239) true).map Grid.toRows)
private def box11104_15_gram32_right : Option (Grid 12) := box11104_15_gram32_rightRows.map Grid.ofRows
private theorem box11104_15_gram32_right_eq : splitChild? row11104Orientation.signs box11104_15_gram32_run0 0 0 3 4 (58435458865239) true = box11104_15_gram32_right := by decide +kernel

private def box11104_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram32_left.bind (run row11104Orientation.signs 32 0x74b2b47274525432b48054ba42b7b2975376b4a5b285746575a4b483b57354637263924382438043b04265328490324054bab297b097b28575a4b483b573b0737563546372634263824390438043653284903240a7b9b497b39775a4b27497649364b483b2737463546342639043804340313240))).map Grid.toRows)
private def box11104_15_gram33_run0 : Option (Grid 12) := box11104_15_gram33_run0Rows.map Grid.ofRows
private theorem box11104_15_gram33_run0_eq : (box11104_15_gram32_left.bind (run row11104Orientation.signs 32 0x74b2b47274525432b48054ba42b7b2975376b4a5b285746575a4b483b57354637263924382438043b04265328490324054bab297b097b28575a4b483b573b0737563546372634263824390438043653284903240a7b9b497b39775a4b27497649364b483b2737463546342639043804340313240)) = box11104_15_gram33_run0 := by decide +kernel

private def box11104_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram33_run0.bind (run row11104Orientation.signs 26 0x74b2b47274525432b48054ba42b7b2975376b4a5b285746575a4b483b57354637263924382438043b04265328490324054bab297))).map Grid.toRows)
private def box11104_15_gram33_run32 : Option (Grid 12) := box11104_15_gram33_run32Rows.map Grid.ofRows
private theorem box11104_15_gram33_run32_eq : (box11104_15_gram33_run0.bind (run row11104Orientation.signs 26 0x74b2b47274525432b48054ba42b7b2975376b4a5b285746575a4b483b57354637263924382438043b04265328490324054bab297)) = box11104_15_gram33_run32 := by decide +kernel

private theorem box11104_15_gram33_run : box11104_15_gram32_left.bind (run row11104Orientation.signs 58 0x74b2b47274525432b48054ba42b7b2975376b4a5b285746575a4b483b57354637263924382438043b04265328490324054bab297b097b28575a4b483b573b0737563546372634263824390438043653284903240a7b9b497b39775a4b27497649364b483b2737463546342639043804340313240) = box11104_15_gram33_run32 :=
  run_from_eq row11104Orientation.signs 32 26 0x74b2b47274525432b48054ba42b7b2975376b4a5b285746575a4b483b57354637263924382438043b04265328490324054bab297b097b28575a4b483b573b0737563546372634263824390438043653284903240a7b9b497b39775a4b27497649364b483b2737463546342639043804340313240 box11104_15_gram33_run0_eq (box11104_15_gram33_run32_eq)

def box11104_15_gram33 : Tree 12 := .close 58 0x74b2b47274525432b48054ba42b7b2975376b4a5b285746575a4b483b57354637263924382438043b04265328490324054bab297b097b28575a4b483b573b0737563546372634263824390438043653284903240a7b9b497b39775a4b27497649364b483b2737463546342639043804340313240
private theorem box11104_15_gram33_checked : box11104_15_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram33_run (by decide +kernel)

private def box11104_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram32_right.bind (run row11104Orientation.signs 32 0x542054ba50b8b097b4a5b5a4b573b472b042b980b48054bab297b28575a4b57375635463726382438043b04265328490b480324054bab097b28575a4b573b073756354634263924382439043804365328490b5403240a7b9b497b397b09797649364b483b273b073746354634263706390438043604350434031))).map Grid.toRows)
private def box11104_15_gram34_run0 : Option (Grid 12) := box11104_15_gram34_run0Rows.map Grid.ofRows
private theorem box11104_15_gram34_run0_eq : (box11104_15_gram32_right.bind (run row11104Orientation.signs 32 0x542054ba50b8b097b4a5b5a4b573b472b042b980b48054bab297b28575a4b57375635463726382438043b04265328490b480324054bab097b28575a4b573b073756354634263924382439043804365328490b5403240a7b9b497b397b09797649364b483b273b073746354634263706390438043604350434031)) = box11104_15_gram34_run0 := by decide +kernel

private def box11104_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram34_run0.bind (run row11104Orientation.signs 29 0x542054ba50b8b097b4a5b5a4b573b472b042b980b48054bab297b28575a4b57375635463726382438043b04265328490b480324054bab097b285))).map Grid.toRows)
private def box11104_15_gram34_run32 : Option (Grid 12) := box11104_15_gram34_run32Rows.map Grid.ofRows
private theorem box11104_15_gram34_run32_eq : (box11104_15_gram34_run0.bind (run row11104Orientation.signs 29 0x542054ba50b8b097b4a5b5a4b573b472b042b980b48054bab297b28575a4b57375635463726382438043b04265328490b480324054bab097b285)) = box11104_15_gram34_run32 := by decide +kernel

private theorem box11104_15_gram34_run : box11104_15_gram32_right.bind (run row11104Orientation.signs 61 0x542054ba50b8b097b4a5b5a4b573b472b042b980b48054bab297b28575a4b57375635463726382438043b04265328490b480324054bab097b28575a4b573b073756354634263924382439043804365328490b5403240a7b9b497b397b09797649364b483b273b073746354634263706390438043604350434031) = box11104_15_gram34_run32 :=
  run_from_eq row11104Orientation.signs 32 29 0x542054ba50b8b097b4a5b5a4b573b472b042b980b48054bab297b28575a4b57375635463726382438043b04265328490b480324054bab097b28575a4b573b073756354634263924382439043804365328490b5403240a7b9b497b397b09797649364b483b273b073746354634263706390438043604350434031 box11104_15_gram34_run0_eq (box11104_15_gram34_run32_eq)

def box11104_15_gram34 : Tree 12 := .close 61 0x542054ba50b8b097b4a5b5a4b573b472b042b980b48054bab297b28575a4b57375635463726382438043b04265328490b480324054bab097b28575a4b573b073756354634263924382439043804365328490b5403240a7b9b497b397b09797649364b483b273b073746354634263706390438043604350434031
private theorem box11104_15_gram34_checked : box11104_15_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram34_run (by decide +kernel)

def box11104_15_gram32 : Tree 12 := .split 13 0x75218490a7b9b397976474637263516321638043756265328490 3 4 (58435458865239) box11104_15_gram33 box11104_15_gram34
private theorem box11104_15_gram32_checked : box11104_15_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram32_run box11104_15_gram32_left_eq box11104_15_gram32_right_eq box11104_15_gram33_checked box11104_15_gram34_checked

def box11104_15_gram28 : Tree 12 := .split 8 0x90433240743093647063604390414031 3 6 (60249436892162) box11104_15_gram29 box11104_15_gram32
private theorem box11104_15_gram28_checked : box11104_15_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram28_run box11104_15_gram28_left_eq box11104_15_gram28_right_eq box11104_15_gram29_checked box11104_15_gram32_checked

def box11104_15_gram18 : Tree 12 := .split 0 0x0 3 4 (48915763228027) box11104_15_gram19 box11104_15_gram28
theorem box11104_15_gram18_checked : box11104_15_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram18_run box11104_15_gram18_left_eq box11104_15_gram18_right_eq box11104_15_gram19_checked box11104_15_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
