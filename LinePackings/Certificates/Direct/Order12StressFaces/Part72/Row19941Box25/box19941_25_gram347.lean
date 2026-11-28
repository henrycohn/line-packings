module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram335_right.bind (run row19941Orientation.signs 3 0xb251b051b731))).map Grid.toRows)
private def box19941_25_gram347_run0 : Option (Grid 12) := box19941_25_gram347_run0Rows.map Grid.ofRows
private theorem box19941_25_gram347_run0_eq : (box19941_25_gram335_right.bind (run row19941Orientation.signs 3 0xb251b051b731)) = box19941_25_gram347_run0 := by decide +kernel

private theorem box19941_25_gram347_run : box19941_25_gram335_right.bind (run row19941Orientation.signs 3 0xb251b051b731) = box19941_25_gram347_run0 :=
  box19941_25_gram347_run0_eq

private def box19941_25_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram347_run0 0 0 4 11 (95180821442663) false).map Grid.toRows)
private def box19941_25_gram347_left : Option (Grid 12) := box19941_25_gram347_leftRows.map Grid.ofRows
private theorem box19941_25_gram347_left_eq : splitChild? row19941Orientation.signs box19941_25_gram347_run0 0 0 4 11 (95180821442663) false = box19941_25_gram347_left := by decide +kernel

private def box19941_25_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram347_run0 0 0 4 11 (95180821442663) true).map Grid.toRows)
private def box19941_25_gram347_right : Option (Grid 12) := box19941_25_gram347_rightRows.map Grid.ofRows
private theorem box19941_25_gram347_right_eq : splitChild? row19941Orientation.signs box19941_25_gram347_run0 0 0 4 11 (95180821442663) true = box19941_25_gram347_right := by decide +kernel

private def box19941_25_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram347_left.bind (run row19941Orientation.signs 5 0x4351a251a5b4a1b454b1))).map Grid.toRows)
private def box19941_25_gram348_run0 : Option (Grid 12) := box19941_25_gram348_run0Rows.map Grid.ofRows
private theorem box19941_25_gram348_run0_eq : (box19941_25_gram347_left.bind (run row19941Orientation.signs 5 0x4351a251a5b4a1b454b1)) = box19941_25_gram348_run0 := by decide +kernel

private theorem box19941_25_gram348_run : box19941_25_gram347_left.bind (run row19941Orientation.signs 5 0x4351a251a5b4a1b454b1) = box19941_25_gram348_run0 :=
  box19941_25_gram348_run0_eq

private def box19941_25_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram348_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram348_left : Option (Grid 12) := box19941_25_gram348_leftRows.map Grid.ofRows
private theorem box19941_25_gram348_left_eq : splitChild? row19941Orientation.signs box19941_25_gram348_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram348_left := by decide +kernel

private def box19941_25_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram348_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram348_right : Option (Grid 12) := box19941_25_gram348_rightRows.map Grid.ofRows
private theorem box19941_25_gram348_right_eq : splitChild? row19941Orientation.signs box19941_25_gram348_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram348_right := by decide +kernel

private def box19941_25_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram348_left.bind (run row19941Orientation.signs 4 0x70b474bab731b031))).map Grid.toRows)
private def box19941_25_gram349_run0 : Option (Grid 12) := box19941_25_gram349_run0Rows.map Grid.ofRows
private theorem box19941_25_gram349_run0_eq : (box19941_25_gram348_left.bind (run row19941Orientation.signs 4 0x70b474bab731b031)) = box19941_25_gram349_run0 := by decide +kernel

private theorem box19941_25_gram349_run : box19941_25_gram348_left.bind (run row19941Orientation.signs 4 0x70b474bab731b031) = box19941_25_gram349_run0 :=
  box19941_25_gram349_run0_eq

private def box19941_25_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram349_run0 0 0 1 11 (106521794291261) false).map Grid.toRows)
private def box19941_25_gram349_left : Option (Grid 12) := box19941_25_gram349_leftRows.map Grid.ofRows
private theorem box19941_25_gram349_left_eq : splitChild? row19941Orientation.signs box19941_25_gram349_run0 0 0 1 11 (106521794291261) false = box19941_25_gram349_left := by decide +kernel

private def box19941_25_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram349_run0 0 0 1 11 (106521794291261) true).map Grid.toRows)
private def box19941_25_gram349_right : Option (Grid 12) := box19941_25_gram349_rightRows.map Grid.ofRows
private theorem box19941_25_gram349_right_eq : splitChild? row19941Orientation.signs box19941_25_gram349_run0 0 0 1 11 (106521794291261) true = box19941_25_gram349_right := by decide +kernel

private def box19941_25_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram349_left.bind (run row19941Orientation.signs 17 0xa65365326320605250b1b07395a4a3546571435174ba71baa5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_25_gram350_run0 : Option (Grid 12) := box19941_25_gram350_run0Rows.map Grid.ofRows
private theorem box19941_25_gram350_run0_eq : (box19941_25_gram349_left.bind (run row19941Orientation.signs 17 0xa65365326320605250b1b07395a4a3546571435174ba71baa5b4a1b454b1b051b731)) = box19941_25_gram350_run0 := by decide +kernel

private theorem box19941_25_gram350_run : box19941_25_gram349_left.bind (run row19941Orientation.signs 17 0xa65365326320605250b1b07395a4a3546571435174ba71baa5b4a1b454b1b051b731) = box19941_25_gram350_run0 :=
  box19941_25_gram350_run0_eq

private def box19941_25_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram350_run0 0 0 4 11 (83839848594065) false).map Grid.toRows)
private def box19941_25_gram350_left : Option (Grid 12) := box19941_25_gram350_leftRows.map Grid.ofRows
private theorem box19941_25_gram350_left_eq : splitChild? row19941Orientation.signs box19941_25_gram350_run0 0 0 4 11 (83839848594065) false = box19941_25_gram350_left := by decide +kernel

private def box19941_25_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram350_run0 0 0 4 11 (83839848594065) true).map Grid.toRows)
private def box19941_25_gram350_right : Option (Grid 12) := box19941_25_gram350_rightRows.map Grid.ofRows
private theorem box19941_25_gram350_right_eq : splitChild? row19941Orientation.signs box19941_25_gram350_run0 0 0 4 11 (83839848594065) true = box19941_25_gram350_right := by decide +kernel

private def box19941_25_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram350_left.bind (run row19941Orientation.signs 17 0x84b06120b6a7a653605250b1a3417031403143ba71ba6175a5b4a1b4b07354b1b341))).map Grid.toRows)
private def box19941_25_gram351_run0 : Option (Grid 12) := box19941_25_gram351_run0Rows.map Grid.ofRows
private theorem box19941_25_gram351_run0_eq : (box19941_25_gram350_left.bind (run row19941Orientation.signs 17 0x84b06120b6a7a653605250b1a3417031403143ba71ba6175a5b4a1b4b07354b1b341)) = box19941_25_gram351_run0 := by decide +kernel

private theorem box19941_25_gram351_run : box19941_25_gram350_left.bind (run row19941Orientation.signs 17 0x84b06120b6a7a653605250b1a3417031403143ba71ba6175a5b4a1b4b07354b1b341) = box19941_25_gram351_run0 :=
  box19941_25_gram351_run0_eq

private def box19941_25_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram351_run0 0 0 3 11 (-103729090866680) false).map Grid.toRows)
private def box19941_25_gram351_left : Option (Grid 12) := box19941_25_gram351_leftRows.map Grid.ofRows
private theorem box19941_25_gram351_left_eq : splitChild? row19941Orientation.signs box19941_25_gram351_run0 0 0 3 11 (-103729090866680) false = box19941_25_gram351_left := by decide +kernel

private def box19941_25_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram351_run0 0 0 3 11 (-103729090866680) true).map Grid.toRows)
private def box19941_25_gram351_right : Option (Grid 12) := box19941_25_gram351_rightRows.map Grid.ofRows
private theorem box19941_25_gram351_right_eq : splitChild? row19941Orientation.signs box19941_25_gram351_run0 0 0 3 11 (-103729090866680) true = box19941_25_gram351_right := by decide +kernel

private def box19941_25_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram351_left.bind (run row19941Orientation.signs 32 0x53a77596a576a675a3659574a6536532a34163b0b690b9809740b6a76375907490626052653292b150b163819081976190416180b26575b461b460b4b974a67491748173b0738073605250b19781b671b341403164b0612074bab6a786a760b49184a8b387b381b3b07364b143b1b671b731))).map Grid.toRows)
private def box19941_25_gram352_run0 : Option (Grid 12) := box19941_25_gram352_run0Rows.map Grid.ofRows
private theorem box19941_25_gram352_run0_eq : (box19941_25_gram351_left.bind (run row19941Orientation.signs 32 0x53a77596a576a675a3659574a6536532a34163b0b690b9809740b6a76375907490626052653292b150b163819081976190416180b26575b461b460b4b974a67491748173b0738073605250b19781b671b341403164b0612074bab6a786a760b49184a8b387b381b3b07364b143b1b671b731)) = box19941_25_gram352_run0 := by decide +kernel

private def box19941_25_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram352_run0.bind (run row19941Orientation.signs 25 0x53a77596a576a675a3659574a6536532a34163b0b690b9809740b6a76375907490626052653292b150b16381908197619041))).map Grid.toRows)
private def box19941_25_gram352_run32 : Option (Grid 12) := box19941_25_gram352_run32Rows.map Grid.ofRows
private theorem box19941_25_gram352_run32_eq : (box19941_25_gram352_run0.bind (run row19941Orientation.signs 25 0x53a77596a576a675a3659574a6536532a34163b0b690b9809740b6a76375907490626052653292b150b16381908197619041)) = box19941_25_gram352_run32 := by decide +kernel

private theorem box19941_25_gram352_run : box19941_25_gram351_left.bind (run row19941Orientation.signs 57 0x53a77596a576a675a3659574a6536532a34163b0b690b9809740b6a76375907490626052653292b150b163819081976190416180b26575b461b460b4b974a67491748173b0738073605250b19781b671b341403164b0612074bab6a786a760b49184a8b387b381b3b07364b143b1b671b731) = box19941_25_gram352_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x53a77596a576a675a3659574a6536532a34163b0b690b9809740b6a76375907490626052653292b150b163819081976190416180b26575b461b460b4b974a67491748173b0738073605250b19781b671b341403164b0612074bab6a786a760b49184a8b387b381b3b07364b143b1b671b731 box19941_25_gram352_run0_eq (box19941_25_gram352_run32_eq)

def box19941_25_gram352 : Tree 12 := .close 57 0x53a77596a576a675a3659574a6536532a34163b0b690b9809740b6a76375907490626052653292b150b163819081976190416180b26575b461b460b4b974a67491748173b0738073605250b19781b671b341403164b0612074bab6a786a760b49184a8b387b381b3b07364b143b1b671b731
private theorem box19941_25_gram352_checked : box19941_25_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram351_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram352_run (by decide +kernel)

private def box19941_25_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram351_right.bind (run row19941Orientation.signs 32 0xa043a362435163b0321063b8a2b3b25321535362b63263203210b6a7a27621b572b3a653b2535362b671b251213063206120321021b5b25360526532603250b121306320321021b5b073b253))).map Grid.toRows)
private def box19941_25_gram353_run0 : Option (Grid 12) := box19941_25_gram353_run0Rows.map Grid.ofRows
private theorem box19941_25_gram353_run0_eq : (box19941_25_gram351_right.bind (run row19941Orientation.signs 32 0xa043a362435163b0321063b8a2b3b25321535362b63263203210b6a7a27621b572b3a653b2535362b671b251213063206120321021b5b25360526532603250b121306320321021b5b073b253)) = box19941_25_gram353_run0 := by decide +kernel

private def box19941_25_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram353_run0.bind (run row19941Orientation.signs 6 0xa043a362435163b0321063b8))).map Grid.toRows)
private def box19941_25_gram353_run32 : Option (Grid 12) := box19941_25_gram353_run32Rows.map Grid.ofRows
private theorem box19941_25_gram353_run32_eq : (box19941_25_gram353_run0.bind (run row19941Orientation.signs 6 0xa043a362435163b0321063b8)) = box19941_25_gram353_run32 := by decide +kernel

private theorem box19941_25_gram353_run : box19941_25_gram351_right.bind (run row19941Orientation.signs 38 0xa043a362435163b0321063b8a2b3b25321535362b63263203210b6a7a27621b572b3a653b2535362b671b251213063206120321021b5b25360526532603250b121306320321021b5b073b253) = box19941_25_gram353_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xa043a362435163b0321063b8a2b3b25321535362b63263203210b6a7a27621b572b3a653b2535362b671b251213063206120321021b5b25360526532603250b121306320321021b5b073b253 box19941_25_gram353_run0_eq (box19941_25_gram353_run32_eq)

def box19941_25_gram353 : Tree 12 := .close 38 0xa043a362435163b0321063b8a2b3b25321535362b63263203210b6a7a27621b572b3a653b2535362b671b251213063206120321021b5b25360526532603250b121306320321021b5b073b253
private theorem box19941_25_gram353_checked : box19941_25_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram351_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram353_run (by decide +kernel)

def box19941_25_gram351 : Tree 12 := .split 17 0x84b06120b6a7a653605250b1a3417031403143ba71ba6175a5b4a1b4b07354b1b341 3 11 (-103729090866680) box19941_25_gram352 box19941_25_gram353
private theorem box19941_25_gram351_checked : box19941_25_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram350_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram351_run box19941_25_gram351_left_eq box19941_25_gram351_right_eq box19941_25_gram352_checked box19941_25_gram353_checked

private def box19941_25_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram350_right.bind (run row19941Orientation.signs 32 0x609490749062605264b192b1976190414031612074ba65a764a775b461b460b4b974a674917464b1b6714371b74175414031612074bab6a797b461b491a4a974a653605264b150b1b7a1b6714371b74174ba71bab6a7a3756175a5b475b4a1b4b07354b1b741b341))).map Grid.toRows)
private def box19941_25_gram354_run0 : Option (Grid 12) := box19941_25_gram354_run0Rows.map Grid.ofRows
private theorem box19941_25_gram354_run0_eq : (box19941_25_gram350_right.bind (run row19941Orientation.signs 32 0x609490749062605264b192b1976190414031612074ba65a764a775b461b460b4b974a674917464b1b6714371b74175414031612074bab6a797b461b491a4a974a653605264b150b1b7a1b6714371b74174ba71bab6a7a3756175a5b475b4a1b4b07354b1b741b341)) = box19941_25_gram354_run0 := by decide +kernel

private def box19941_25_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram354_run0.bind (run row19941Orientation.signs 20 0x609490749062605264b192b1976190414031612074ba65a764a775b461b460b4b974a674917464b1))).map Grid.toRows)
private def box19941_25_gram354_run32 : Option (Grid 12) := box19941_25_gram354_run32Rows.map Grid.ofRows
private theorem box19941_25_gram354_run32_eq : (box19941_25_gram354_run0.bind (run row19941Orientation.signs 20 0x609490749062605264b192b1976190414031612074ba65a764a775b461b460b4b974a674917464b1)) = box19941_25_gram354_run32 := by decide +kernel

private theorem box19941_25_gram354_run : box19941_25_gram350_right.bind (run row19941Orientation.signs 52 0x609490749062605264b192b1976190414031612074ba65a764a775b461b460b4b974a674917464b1b6714371b74175414031612074bab6a797b461b491a4a974a653605264b150b1b7a1b6714371b74174ba71bab6a7a3756175a5b475b4a1b4b07354b1b741b341) = box19941_25_gram354_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x609490749062605264b192b1976190414031612074ba65a764a775b461b460b4b974a674917464b1b6714371b74175414031612074bab6a797b461b491a4a974a653605264b150b1b7a1b6714371b74174ba71bab6a7a3756175a5b475b4a1b4b07354b1b741b341 box19941_25_gram354_run0_eq (box19941_25_gram354_run32_eq)

def box19941_25_gram354 : Tree 12 := .close 52 0x609490749062605264b192b1976190414031612074ba65a764a775b461b460b4b974a674917464b1b6714371b74175414031612074bab6a797b461b491a4a974a653605264b150b1b7a1b6714371b74174ba71bab6a7a3756175a5b475b4a1b4b07354b1b741b341
private theorem box19941_25_gram354_checked : box19941_25_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram350_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram354_run (by decide +kernel)

def box19941_25_gram350 : Tree 12 := .split 17 0xa65365326320605250b1b07395a4a3546571435174ba71baa5b4a1b454b1b051b731 4 11 (83839848594065) box19941_25_gram351 box19941_25_gram354
private theorem box19941_25_gram350_checked : box19941_25_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram349_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram350_run box19941_25_gram350_left_eq box19941_25_gram350_right_eq box19941_25_gram351_checked box19941_25_gram354_checked

private def box19941_25_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram349_right.bind (run row19941Orientation.signs 32 0xb6a3b653a362a632653253b163b0b630321063b8b6a721b5a354a2b3a653b2536052b632653250b1b341b031321063b8a5b4b253215354b1a3b153b143b1b671b341b731))).map Grid.toRows)
private def box19941_25_gram355_run0 : Option (Grid 12) := box19941_25_gram355_run0Rows.map Grid.ofRows
private theorem box19941_25_gram355_run0_eq : (box19941_25_gram349_right.bind (run row19941Orientation.signs 32 0xb6a3b653a362a632653253b163b0b630321063b8b6a721b5a354a2b3a653b2536052b632653250b1b341b031321063b8a5b4b253215354b1a3b153b143b1b671b341b731)) = box19941_25_gram355_run0 := by decide +kernel

private def box19941_25_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram355_run0.bind (run row19941Orientation.signs 2 0xb6a3b653))).map Grid.toRows)
private def box19941_25_gram355_run32 : Option (Grid 12) := box19941_25_gram355_run32Rows.map Grid.ofRows
private theorem box19941_25_gram355_run32_eq : (box19941_25_gram355_run0.bind (run row19941Orientation.signs 2 0xb6a3b653)) = box19941_25_gram355_run32 := by decide +kernel

private theorem box19941_25_gram355_run : box19941_25_gram349_right.bind (run row19941Orientation.signs 34 0xb6a3b653a362a632653253b163b0b630321063b8b6a721b5a354a2b3a653b2536052b632653250b1b341b031321063b8a5b4b253215354b1a3b153b143b1b671b341b731) = box19941_25_gram355_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xb6a3b653a362a632653253b163b0b630321063b8b6a721b5a354a2b3a653b2536052b632653250b1b341b031321063b8a5b4b253215354b1a3b153b143b1b671b341b731 box19941_25_gram355_run0_eq (box19941_25_gram355_run32_eq)

def box19941_25_gram355 : Tree 12 := .close 34 0xb6a3b653a362a632653253b163b0b630321063b8b6a721b5a354a2b3a653b2536052b632653250b1b341b031321063b8a5b4b253215354b1a3b153b143b1b671b341b731
private theorem box19941_25_gram355_checked : box19941_25_gram355.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram349_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram355_run (by decide +kernel)

def box19941_25_gram349 : Tree 12 := .split 4 0x70b474bab731b031 1 11 (106521794291261) box19941_25_gram350 box19941_25_gram355
private theorem box19941_25_gram349_checked : box19941_25_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram348_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram349_run box19941_25_gram349_left_eq box19941_25_gram349_right_eq box19941_25_gram350_checked box19941_25_gram355_checked

private def box19941_25_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram348_right.bind (run row19941Orientation.signs 15 0xb2532130321021b5b25360322130321021b5b2532130321043ba21b5b253))).map Grid.toRows)
private def box19941_25_gram356_run0 : Option (Grid 12) := box19941_25_gram356_run0Rows.map Grid.ofRows
private theorem box19941_25_gram356_run0_eq : (box19941_25_gram348_right.bind (run row19941Orientation.signs 15 0xb2532130321021b5b25360322130321021b5b2532130321043ba21b5b253)) = box19941_25_gram356_run0 := by decide +kernel

private theorem box19941_25_gram356_run : box19941_25_gram348_right.bind (run row19941Orientation.signs 15 0xb2532130321021b5b25360322130321021b5b2532130321043ba21b5b253) = box19941_25_gram356_run0 :=
  box19941_25_gram356_run0_eq

private def box19941_25_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram356_run0 0 0 1 11 (106521794291261) false).map Grid.toRows)
private def box19941_25_gram356_left : Option (Grid 12) := box19941_25_gram356_leftRows.map Grid.ofRows
private theorem box19941_25_gram356_left_eq : splitChild? row19941Orientation.signs box19941_25_gram356_run0 0 0 1 11 (106521794291261) false = box19941_25_gram356_left := by decide +kernel

private def box19941_25_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram356_run0 0 0 1 11 (106521794291261) true).map Grid.toRows)
private def box19941_25_gram356_right : Option (Grid 12) := box19941_25_gram356_rightRows.map Grid.ofRows
private theorem box19941_25_gram356_right_eq : splitChild? row19941Orientation.signs box19941_25_gram356_run0 0 0 1 11 (106521794291261) true = box19941_25_gram356_right := by decide +kernel

private def box19941_25_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram356_left.bind (run row19941Orientation.signs 27 0xa365a354a5b3a653536265324351b34163203210a3b543b521b5a5b3b253536260526532a5b1502121306320321021b5a1b4a35454b1))).map Grid.toRows)
private def box19941_25_gram357_run0 : Option (Grid 12) := box19941_25_gram357_run0Rows.map Grid.ofRows
private theorem box19941_25_gram357_run0_eq : (box19941_25_gram356_left.bind (run row19941Orientation.signs 27 0xa365a354a5b3a653536265324351b34163203210a3b543b521b5a5b3b253536260526532a5b1502121306320321021b5a1b4a35454b1)) = box19941_25_gram357_run0 := by decide +kernel

private theorem box19941_25_gram357_run : box19941_25_gram356_left.bind (run row19941Orientation.signs 27 0xa365a354a5b3a653536265324351b34163203210a3b543b521b5a5b3b253536260526532a5b1502121306320321021b5a1b4a35454b1) = box19941_25_gram357_run0 :=
  box19941_25_gram357_run0_eq

def box19941_25_gram357 : Tree 12 := .close 27 0xa365a354a5b3a653536265324351b34163203210a3b543b521b5a5b3b253536260526532a5b1502121306320321021b5a1b4a35454b1
private theorem box19941_25_gram357_checked : box19941_25_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram356_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram357_run (by decide +kernel)

private def box19941_25_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram356_right.bind (run row19941Orientation.signs 16 0x70b4b7546052b0415041403174ba75b4b754a354435175ba74ba54b1b051b731))).map Grid.toRows)
private def box19941_25_gram358_run0 : Option (Grid 12) := box19941_25_gram358_run0Rows.map Grid.ofRows
private theorem box19941_25_gram358_run0_eq : (box19941_25_gram356_right.bind (run row19941Orientation.signs 16 0x70b4b7546052b0415041403174ba75b4b754a354435175ba74ba54b1b051b731)) = box19941_25_gram358_run0 := by decide +kernel

private theorem box19941_25_gram358_run : box19941_25_gram356_right.bind (run row19941Orientation.signs 16 0x70b4b7546052b0415041403174ba75b4b754a354435175ba74ba54b1b051b731) = box19941_25_gram358_run0 :=
  box19941_25_gram358_run0_eq

private def box19941_25_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram358_run0 0 0 3 11 (-83839848594067) false).map Grid.toRows)
private def box19941_25_gram358_left : Option (Grid 12) := box19941_25_gram358_leftRows.map Grid.ofRows
private theorem box19941_25_gram358_left_eq : splitChild? row19941Orientation.signs box19941_25_gram358_run0 0 0 3 11 (-83839848594067) false = box19941_25_gram358_left := by decide +kernel

private def box19941_25_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram358_run0 0 0 3 11 (-83839848594067) true).map Grid.toRows)
private def box19941_25_gram358_right : Option (Grid 12) := box19941_25_gram358_rightRows.map Grid.ofRows
private theorem box19941_25_gram358_right_eq : splitChild? row19941Orientation.signs box19941_25_gram358_run0 0 0 3 11 (-83839848594067) true = box19941_25_gram358_right := by decide +kernel

private def box19941_25_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram358_left.bind (run row19941Orientation.signs 32 0x5362321065a7a5b321535362a632753163203210a27621b575b4b253725353622130321021b5a354a2b372b3b25353622130321021b5a653b2535362321074ba21b5a5b3b25353626532b73021306320321021b5b073b253))).map Grid.toRows)
private def box19941_25_gram359_run0 : Option (Grid 12) := box19941_25_gram359_run0Rows.map Grid.ofRows
private theorem box19941_25_gram359_run0_eq : (box19941_25_gram358_left.bind (run row19941Orientation.signs 32 0x5362321065a7a5b321535362a632753163203210a27621b575b4b253725353622130321021b5a354a2b372b3b25353622130321021b5a653b2535362321074ba21b5a5b3b25353626532b73021306320321021b5b073b253)) = box19941_25_gram359_run0 := by decide +kernel

private def box19941_25_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram359_run0.bind (run row19941Orientation.signs 12 0x5362321065a7a5b321535362a632753163203210a27621b5))).map Grid.toRows)
private def box19941_25_gram359_run32 : Option (Grid 12) := box19941_25_gram359_run32Rows.map Grid.ofRows
private theorem box19941_25_gram359_run32_eq : (box19941_25_gram359_run0.bind (run row19941Orientation.signs 12 0x5362321065a7a5b321535362a632753163203210a27621b5)) = box19941_25_gram359_run32 := by decide +kernel

private theorem box19941_25_gram359_run : box19941_25_gram358_left.bind (run row19941Orientation.signs 44 0x5362321065a7a5b321535362a632753163203210a27621b575b4b253725353622130321021b5a354a2b372b3b25353622130321021b5a653b2535362321074ba21b5a5b3b25353626532b73021306320321021b5b073b253) = box19941_25_gram359_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x5362321065a7a5b321535362a632753163203210a27621b575b4b253725353622130321021b5a354a2b372b3b25353622130321021b5a653b2535362321074ba21b5a5b3b25353626532b73021306320321021b5b073b253 box19941_25_gram359_run0_eq (box19941_25_gram359_run32_eq)

def box19941_25_gram359 : Tree 12 := .close 44 0x5362321065a7a5b321535362a632753163203210a27621b575b4b253725353622130321021b5a354a2b372b3b25353622130321021b5a653b2535362321074ba21b5a5b3b25353626532b73021306320321021b5b073b253
private theorem box19941_25_gram359_checked : box19941_25_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram358_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram359_run (by decide +kernel)

private def box19941_25_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram358_right.bind (run row19941Orientation.signs 28 0xa632a35163b0321063b8b6a7a276a5b3a2b372b3a653b2537253215353626052b6326532b6715021b730213063206120321021b5b073b253))).map Grid.toRows)
private def box19941_25_gram360_run0 : Option (Grid 12) := box19941_25_gram360_run0Rows.map Grid.ofRows
private theorem box19941_25_gram360_run0_eq : (box19941_25_gram358_right.bind (run row19941Orientation.signs 28 0xa632a35163b0321063b8b6a7a276a5b3a2b372b3a653b2537253215353626052b6326532b6715021b730213063206120321021b5b073b253)) = box19941_25_gram360_run0 := by decide +kernel

private theorem box19941_25_gram360_run : box19941_25_gram358_right.bind (run row19941Orientation.signs 28 0xa632a35163b0321063b8b6a7a276a5b3a2b372b3a653b2537253215353626052b6326532b6715021b730213063206120321021b5b073b253) = box19941_25_gram360_run0 :=
  box19941_25_gram360_run0_eq

def box19941_25_gram360 : Tree 12 := .close 28 0xa632a35163b0321063b8b6a7a276a5b3a2b372b3a653b2537253215353626052b6326532b6715021b730213063206120321021b5b073b253
private theorem box19941_25_gram360_checked : box19941_25_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram358_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram360_run (by decide +kernel)

def box19941_25_gram358 : Tree 12 := .split 16 0x70b4b7546052b0415041403174ba75b4b754a354435175ba74ba54b1b051b731 3 11 (-83839848594067) box19941_25_gram359 box19941_25_gram360
private theorem box19941_25_gram358_checked : box19941_25_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram356_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram358_run box19941_25_gram358_left_eq box19941_25_gram358_right_eq box19941_25_gram359_checked box19941_25_gram360_checked

def box19941_25_gram356 : Tree 12 := .split 15 0xb2532130321021b5b25360322130321021b5b2532130321043ba21b5b253 1 11 (106521794291261) box19941_25_gram357 box19941_25_gram358
private theorem box19941_25_gram356_checked : box19941_25_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram348_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram356_run box19941_25_gram356_left_eq box19941_25_gram356_right_eq box19941_25_gram357_checked box19941_25_gram358_checked

def box19941_25_gram348 : Tree 12 := .split 5 0x4351a251a5b4a1b454b1 3 11 (-95180821442664) box19941_25_gram349 box19941_25_gram356
private theorem box19941_25_gram348_checked : box19941_25_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram347_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram348_run box19941_25_gram348_left_eq box19941_25_gram348_right_eq box19941_25_gram349_checked box19941_25_gram356_checked

private def box19941_25_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram347_right.bind (run row19941Orientation.signs 23 0x74bab75474bab75474bab75474bab75474bab75474bab75474bab75474bab75474bab75474baa9b4a5b4a1b454b1))).map Grid.toRows)
private def box19941_25_gram361_run0 : Option (Grid 12) := box19941_25_gram361_run0Rows.map Grid.ofRows
private theorem box19941_25_gram361_run0_eq : (box19941_25_gram347_right.bind (run row19941Orientation.signs 23 0x74bab75474bab75474bab75474bab75474bab75474bab75474bab75474bab75474bab75474baa9b4a5b4a1b454b1)) = box19941_25_gram361_run0 := by decide +kernel

private theorem box19941_25_gram361_run : box19941_25_gram347_right.bind (run row19941Orientation.signs 23 0x74bab75474bab75474bab75474bab75474bab75474bab75474bab75474bab75474bab75474baa9b4a5b4a1b454b1) = box19941_25_gram361_run0 :=
  box19941_25_gram361_run0_eq

private def box19941_25_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram361_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram361_left : Option (Grid 12) := box19941_25_gram361_leftRows.map Grid.ofRows
private theorem box19941_25_gram361_left_eq : splitChild? row19941Orientation.signs box19941_25_gram361_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram361_left := by decide +kernel

private def box19941_25_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram361_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram361_right : Option (Grid 12) := box19941_25_gram361_rightRows.map Grid.ofRows
private theorem box19941_25_gram361_right_eq : splitChild? row19941Orientation.signs box19941_25_gram361_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram361_right := by decide +kernel

private def box19941_25_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram361_left.bind (run row19941Orientation.signs 32 0x91626152653263919321213061203210219661b46094917490745362906261526052653264b1b691639197619261923150212130321074ba93b8b6a764a7219661b460b4b97491746152653264b192b1b69193719761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974b674a67491746152653264b1b671b74174ba63b8b6a7617597b475b4a674b07365b264b1b671b74174bab6a7617575b470b491a4a974a674b74174ba71bab731b031))).map Grid.toRows)
private def box19941_25_gram362_run0 : Option (Grid 12) := box19941_25_gram362_run0Rows.map Grid.ofRows
private theorem box19941_25_gram362_run0_eq : (box19941_25_gram361_left.bind (run row19941Orientation.signs 32 0x91626152653263919321213061203210219661b46094917490745362906261526052653264b1b691639197619261923150212130321074ba93b8b6a764a7219661b460b4b97491746152653264b192b1b69193719761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974b674a67491746152653264b1b671b74174ba63b8b6a7617597b475b4a674b07365b264b1b671b74174bab6a7617575b470b491a4a974a674b74174ba71bab731b031)) = box19941_25_gram362_run0 := by decide +kernel

private def box19941_25_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram362_run0.bind (run row19941Orientation.signs 32 0x91626152653263919321213061203210219661b46094917490745362906261526052653264b1b691639197619261923150212130321074ba93b8b6a764a7219661b460b4b97491746152653264b192b1b69193719761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974b674))).map Grid.toRows)
private def box19941_25_gram362_run32 : Option (Grid 12) := box19941_25_gram362_run32Rows.map Grid.ofRows
private theorem box19941_25_gram362_run32_eq : (box19941_25_gram362_run0.bind (run row19941Orientation.signs 32 0x91626152653263919321213061203210219661b46094917490745362906261526052653264b1b691639197619261923150212130321074ba93b8b6a764a7219661b460b4b97491746152653264b192b1b69193719761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974b674)) = box19941_25_gram362_run32 := by decide +kernel

private def box19941_25_gram362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram362_run32.bind (run row19941Orientation.signs 32 0x91626152653263919321213061203210219661b46094917490745362906261526052653264b1b691639197619261923150212130321074ba93b8b6a764a72196))).map Grid.toRows)
private def box19941_25_gram362_run64 : Option (Grid 12) := box19941_25_gram362_run64Rows.map Grid.ofRows
private theorem box19941_25_gram362_run64_eq : (box19941_25_gram362_run32.bind (run row19941Orientation.signs 32 0x91626152653263919321213061203210219661b46094917490745362906261526052653264b1b691639197619261923150212130321074ba93b8b6a764a72196)) = box19941_25_gram362_run64 := by decide +kernel

private theorem box19941_25_gram362_run : box19941_25_gram361_left.bind (run row19941Orientation.signs 96 0x91626152653263919321213061203210219661b46094917490745362906261526052653264b1b691639197619261923150212130321074ba93b8b6a764a7219661b460b4b97491746152653264b192b1b69193719761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974b674a67491746152653264b1b671b74174ba63b8b6a7617597b475b4a674b07365b264b1b671b74174bab6a7617575b470b491a4a974a674b74174ba71bab731b031) = box19941_25_gram362_run64 :=
  run_from_eq row19941Orientation.signs 32 64 0x91626152653263919321213061203210219661b46094917490745362906261526052653264b1b691639197619261923150212130321074ba93b8b6a764a7219661b460b4b97491746152653264b192b1b69193719761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974b674a67491746152653264b1b671b74174ba63b8b6a7617597b475b4a674b07365b264b1b671b74174bab6a7617575b470b491a4a974a674b74174ba71bab731b031 box19941_25_gram362_run0_eq (run_from_eq row19941Orientation.signs 32 32 0x91626152653263919321213061203210219661b46094917490745362906261526052653264b1b691639197619261923150212130321074ba93b8b6a764a7219661b460b4b97491746152653264b192b1b69193719761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974b674 box19941_25_gram362_run32_eq (box19941_25_gram362_run64_eq))

def box19941_25_gram362 : Tree 12 := .close 96 0x91626152653263919321213061203210219661b46094917490745362906261526052653264b1b691639197619261923150212130321074ba93b8b6a764a7219661b460b4b97491746152653264b192b1b69193719761b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b8b6a764a797b4b974b674a67491746152653264b1b671b74174ba63b8b6a7617597b475b4a674b07365b264b1b671b74174bab6a7617575b470b491a4a974a674b74174ba71bab731b031
private theorem box19941_25_gram362_checked : box19941_25_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram361_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram362_run (by decide +kernel)

private def box19941_25_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram361_right.bind (run row19941Orientation.signs 32 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674917487b36152b632653264b1b671b741321074ba63b8b6a797b491a4a974a674b671b741612074ba6032b7a1b741213074ba71bab74174bab74174bab74174bab754615375326320321074ba21b5b754b2536052753250212130321074ba21b5b754b25375322130321074ba21b5b754b25375322130321074ba21b5b754b253))).map Grid.toRows)
private def box19941_25_gram363_run0 : Option (Grid 12) := box19941_25_gram363_run0Rows.map Grid.ofRows
private theorem box19941_25_gram363_run0_eq : (box19941_25_gram361_right.bind (run row19941Orientation.signs 32 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674917487b36152b632653264b1b671b741321074ba63b8b6a797b491a4a974a674b671b741612074ba6032b7a1b741213074ba71bab74174bab74174bab74174bab754615375326320321074ba21b5b754b2536052753250212130321074ba21b5b754b25375322130321074ba21b5b754b25375322130321074ba21b5b754b253)) = box19941_25_gram363_run0 := by decide +kernel

private def box19941_25_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram363_run0.bind (run row19941Orientation.signs 32 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674917487b36152b632653264b1b671b741321074ba63b8b6a797b491a4a974a674b671b741612074ba6032b7a1b741213074ba71bab74174bab74174bab74174ba))).map Grid.toRows)
private def box19941_25_gram363_run32 : Option (Grid 12) := box19941_25_gram363_run32Rows.map Grid.ofRows
private theorem box19941_25_gram363_run32_eq : (box19941_25_gram363_run0.bind (run row19941Orientation.signs 32 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674917487b36152b632653264b1b671b741321074ba63b8b6a797b491a4a974a674b671b741612074ba6032b7a1b741213074ba71bab74174bab74174bab74174ba)) = box19941_25_gram363_run32 := by decide +kernel

private def box19941_25_gram363_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram363_run32.bind (run row19941Orientation.signs 32 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674))).map Grid.toRows)
private def box19941_25_gram363_run64 : Option (Grid 12) := box19941_25_gram363_run64Rows.map Grid.ofRows
private theorem box19941_25_gram363_run64_eq : (box19941_25_gram363_run32.bind (run row19941Orientation.signs 32 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674)) = box19941_25_gram363_run64 := by decide +kernel

private def box19941_25_gram363_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram363_run64.bind (run row19941Orientation.signs 1 0xb6a7))).map Grid.toRows)
private def box19941_25_gram363_run96 : Option (Grid 12) := box19941_25_gram363_run96Rows.map Grid.ofRows
private theorem box19941_25_gram363_run96_eq : (box19941_25_gram363_run64.bind (run row19941Orientation.signs 1 0xb6a7)) = box19941_25_gram363_run96 := by decide +kernel

private theorem box19941_25_gram363_run : box19941_25_gram361_right.bind (run row19941Orientation.signs 97 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674917487b36152b632653264b1b671b741321074ba63b8b6a797b491a4a974a674b671b741612074ba6032b7a1b741213074ba71bab74174bab74174bab74174bab754615375326320321074ba21b5b754b2536052753250212130321074ba21b5b754b25375322130321074ba21b5b754b25375322130321074ba21b5b754b253) = box19941_25_gram363_run96 :=
  run_from_eq row19941Orientation.signs 32 65 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674917487b36152b632653264b1b671b741321074ba63b8b6a797b491a4a974a674b671b741612074ba6032b7a1b741213074ba71bab74174bab74174bab74174bab754615375326320321074ba21b5b754b2536052753250212130321074ba21b5b754b25375322130321074ba21b5b754b25375322130321074ba21b5b754b253 box19941_25_gram363_run0_eq (run_from_eq row19941Orientation.signs 32 33 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674917487b36152b632653264b1b671b741321074ba63b8b6a797b491a4a974a674b671b741612074ba6032b7a1b741213074ba71bab74174bab74174bab74174ba box19941_25_gram363_run32_eq (run_from_eq row19941Orientation.signs 32 1 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674 box19941_25_gram363_run64_eq (box19941_25_gram363_run96_eq)))

private def box19941_25_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram363_run96 0 0 1 11 (106521794291261) false).map Grid.toRows)
private def box19941_25_gram363_left : Option (Grid 12) := box19941_25_gram363_leftRows.map Grid.ofRows
private theorem box19941_25_gram363_left_eq : splitChild? row19941Orientation.signs box19941_25_gram363_run96 0 0 1 11 (106521794291261) false = box19941_25_gram363_left := by decide +kernel

private def box19941_25_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram363_run96 0 0 1 11 (106521794291261) true).map Grid.toRows)
private def box19941_25_gram363_right : Option (Grid 12) := box19941_25_gram363_rightRows.map Grid.ofRows
private theorem box19941_25_gram363_right_eq : splitChild? row19941Orientation.signs box19941_25_gram363_run96 0 0 1 11 (106521794291261) true = box19941_25_gram363_right := by decide +kernel

private def box19941_25_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram363_left.bind (run row19941Orientation.signs 7 0xa2b1b291b261a261213061203210))).map Grid.toRows)
private def box19941_25_gram364_run0 : Option (Grid 12) := box19941_25_gram364_run0Rows.map Grid.ofRows
private theorem box19941_25_gram364_run0_eq : (box19941_25_gram363_left.bind (run row19941Orientation.signs 7 0xa2b1b291b261a261213061203210)) = box19941_25_gram364_run0 := by decide +kernel

private theorem box19941_25_gram364_run : box19941_25_gram363_left.bind (run row19941Orientation.signs 7 0xa2b1b291b261a261213061203210) = box19941_25_gram364_run0 :=
  box19941_25_gram364_run0_eq

def box19941_25_gram364 : Tree 12 := .close 7 0xa2b1b291b261a261213061203210
private theorem box19941_25_gram364_checked : box19941_25_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram363_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram364_run (by decide +kernel)

private def box19941_25_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram363_right.bind (run row19941Orientation.signs 8 0xa632a2b1b291a26163b0213061203210))).map Grid.toRows)
private def box19941_25_gram365_run0 : Option (Grid 12) := box19941_25_gram365_run0Rows.map Grid.ofRows
private theorem box19941_25_gram365_run0_eq : (box19941_25_gram363_right.bind (run row19941Orientation.signs 8 0xa632a2b1b291a26163b0213061203210)) = box19941_25_gram365_run0 := by decide +kernel

private theorem box19941_25_gram365_run : box19941_25_gram363_right.bind (run row19941Orientation.signs 8 0xa632a2b1b291a26163b0213061203210) = box19941_25_gram365_run0 :=
  box19941_25_gram365_run0_eq

def box19941_25_gram365 : Tree 12 := .close 8 0xa632a2b1b291a26163b0213061203210
private theorem box19941_25_gram365_checked : box19941_25_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram363_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram365_run (by decide +kernel)

def box19941_25_gram363 : Tree 12 := .split 97 0xb6a7a296a1962196a67575b461b4b974a974a6749174a5b360b3978361526052b632653264b192b1b7415021213074ba61b993b863b8a3b7b6a764a761b4b974a674917487b36152b632653264b1b671b741321074ba63b8b6a797b491a4a974a674b671b741612074ba6032b7a1b741213074ba71bab74174bab74174bab74174bab754615375326320321074ba21b5b754b2536052753250212130321074ba21b5b754b25375322130321074ba21b5b754b25375322130321074ba21b5b754b253 1 11 (106521794291261) box19941_25_gram364 box19941_25_gram365
private theorem box19941_25_gram363_checked : box19941_25_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram361_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram363_run box19941_25_gram363_left_eq box19941_25_gram363_right_eq box19941_25_gram364_checked box19941_25_gram365_checked

def box19941_25_gram361 : Tree 12 := .split 23 0x74bab75474bab75474bab75474bab75474bab75474bab75474bab75474bab75474bab75474baa9b4a5b4a1b454b1 3 11 (-95180821442664) box19941_25_gram362 box19941_25_gram363
private theorem box19941_25_gram361_checked : box19941_25_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram347_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram361_run box19941_25_gram361_left_eq box19941_25_gram361_right_eq box19941_25_gram362_checked box19941_25_gram363_checked

def box19941_25_gram347 : Tree 12 := .split 3 0xb251b051b731 4 11 (95180821442663) box19941_25_gram348 box19941_25_gram361
theorem box19941_25_gram347_checked : box19941_25_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram335_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram347_run box19941_25_gram347_left_eq box19941_25_gram347_right_eq box19941_25_gram348_checked box19941_25_gram361_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
