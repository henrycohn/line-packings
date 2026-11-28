module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram347_left.bind (run row30328Orientation.signs 9 0x71a56372a0513270a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram348_run0 : Option (Grid 12) := box30328_29_gram348_run0Rows.map Grid.ofRows
private theorem box30328_29_gram348_run0_eq : (box30328_29_gram347_left.bind (run row30328Orientation.signs 9 0x71a56372a0513270a8b572b5a1b5b2a5ba75)) = box30328_29_gram348_run0 := by decide +kernel

private theorem box30328_29_gram348_run : box30328_29_gram347_left.bind (run row30328Orientation.signs 9 0x71a56372a0513270a8b572b5a1b5b2a5ba75) = box30328_29_gram348_run0 :=
  box30328_29_gram348_run0_eq

private def box30328_29_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram348_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram348_left : Option (Grid 12) := box30328_29_gram348_leftRows.map Grid.ofRows
private theorem box30328_29_gram348_left_eq : splitChild? row30328Orientation.signs box30328_29_gram348_run0 0 0 0 7 (108078129635756) false = box30328_29_gram348_left := by decide +kernel

private def box30328_29_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram348_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram348_right : Option (Grid 12) := box30328_29_gram348_rightRows.map Grid.ofRows
private theorem box30328_29_gram348_right_eq : splitChild? row30328Orientation.signs box30328_29_gram348_run0 0 0 0 7 (108078129635756) true = box30328_29_gram348_right := by decide +kernel

private theorem box30328_29_gram349_run : box30328_29_gram348_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram348_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram348_left

private def box30328_29_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram348_left 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram349_left : Option (Grid 12) := box30328_29_gram349_leftRows.map Grid.ofRows
private theorem box30328_29_gram349_left_eq : splitChild? row30328Orientation.signs box30328_29_gram348_left 0 0 0 5 (130578416770589) false = box30328_29_gram349_left := by decide +kernel

private def box30328_29_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram348_left 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram349_right : Option (Grid 12) := box30328_29_gram349_rightRows.map Grid.ofRows
private theorem box30328_29_gram349_right_eq : splitChild? row30328Orientation.signs box30328_29_gram348_left 0 0 0 5 (130578416770589) true = box30328_29_gram349_right := by decide +kernel

private def box30328_29_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram349_left.bind (run row30328Orientation.signs 16 0xb052b210b073b3a0b073a051b3a0a372a172a072b052a0513270725071502150))).map Grid.toRows)
private def box30328_29_gram350_run0 : Option (Grid 12) := box30328_29_gram350_run0Rows.map Grid.ofRows
private theorem box30328_29_gram350_run0_eq : (box30328_29_gram349_left.bind (run row30328Orientation.signs 16 0xb052b210b073b3a0b073a051b3a0a372a172a072b052a0513270725071502150)) = box30328_29_gram350_run0 := by decide +kernel

private theorem box30328_29_gram350_run : box30328_29_gram349_left.bind (run row30328Orientation.signs 16 0xb052b210b073b3a0b073a051b3a0a372a172a072b052a0513270725071502150) = box30328_29_gram350_run0 :=
  box30328_29_gram350_run0_eq

private def box30328_29_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram350_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram350_left : Option (Grid 12) := box30328_29_gram350_leftRows.map Grid.ofRows
private theorem box30328_29_gram350_left_eq : splitChild? row30328Orientation.signs box30328_29_gram350_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram350_left := by decide +kernel

private def box30328_29_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram350_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram350_right : Option (Grid 12) := box30328_29_gram350_rightRows.map Grid.ofRows
private theorem box30328_29_gram350_right_eq : splitChild? row30328Orientation.signs box30328_29_gram350_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram350_right := by decide +kernel

private def box30328_29_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram350_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram351_run0 : Option (Grid 12) := box30328_29_gram351_run0Rows.map Grid.ofRows
private theorem box30328_29_gram351_run0_eq : (box30328_29_gram350_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram351_run0 := by decide +kernel

private theorem box30328_29_gram351_run : box30328_29_gram350_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram351_run0 :=
  box30328_29_gram351_run0_eq

def box30328_29_gram351 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram351_checked : box30328_29_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram350_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram351_run (by decide +kernel)

private def box30328_29_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram350_right.bind (run row30328Orientation.signs 8 0x875353b7b370b3a0a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram352_run0 : Option (Grid 12) := box30328_29_gram352_run0Rows.map Grid.ofRows
private theorem box30328_29_gram352_run0_eq : (box30328_29_gram350_right.bind (run row30328Orientation.signs 8 0x875353b7b370b3a0a0b571a5b0a5ba75)) = box30328_29_gram352_run0 := by decide +kernel

private theorem box30328_29_gram352_run : box30328_29_gram350_right.bind (run row30328Orientation.signs 8 0x875353b7b370b3a0a0b571a5b0a5ba75) = box30328_29_gram352_run0 :=
  box30328_29_gram352_run0_eq

private def box30328_29_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram352_run0 0 0 0 7 (102453057852047) false).map Grid.toRows)
private def box30328_29_gram352_left : Option (Grid 12) := box30328_29_gram352_leftRows.map Grid.ofRows
private theorem box30328_29_gram352_left_eq : splitChild? row30328Orientation.signs box30328_29_gram352_run0 0 0 0 7 (102453057852047) false = box30328_29_gram352_left := by decide +kernel

private def box30328_29_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram352_run0 0 0 0 7 (102453057852047) true).map Grid.toRows)
private def box30328_29_gram352_right : Option (Grid 12) := box30328_29_gram352_rightRows.map Grid.ofRows
private theorem box30328_29_gram352_right_eq : splitChild? row30328Orientation.signs box30328_29_gram352_run0 0 0 0 7 (102453057852047) true = box30328_29_gram352_right := by decide +kernel

private def box30328_29_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram352_left.bind (run row30328Orientation.signs 15 0x63b886a08073a8538753a672a072607243b8a3b753b731b7b073b3707120))).map Grid.toRows)
private def box30328_29_gram353_run0 : Option (Grid 12) := box30328_29_gram353_run0Rows.map Grid.ofRows
private theorem box30328_29_gram353_run0_eq : (box30328_29_gram352_left.bind (run row30328Orientation.signs 15 0x63b886a08073a8538753a672a072607243b8a3b753b731b7b073b3707120)) = box30328_29_gram353_run0 := by decide +kernel

private theorem box30328_29_gram353_run : box30328_29_gram352_left.bind (run row30328Orientation.signs 15 0x63b886a08073a8538753a672a072607243b8a3b753b731b7b073b3707120) = box30328_29_gram353_run0 :=
  box30328_29_gram353_run0_eq

private def box30328_29_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram353_run0 0 0 0 5 (124953344986881) false).map Grid.toRows)
private def box30328_29_gram353_left : Option (Grid 12) := box30328_29_gram353_leftRows.map Grid.ofRows
private theorem box30328_29_gram353_left_eq : splitChild? row30328Orientation.signs box30328_29_gram353_run0 0 0 0 5 (124953344986881) false = box30328_29_gram353_left := by decide +kernel

private def box30328_29_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram353_run0 0 0 0 5 (124953344986881) true).map Grid.toRows)
private def box30328_29_gram353_right : Option (Grid 12) := box30328_29_gram353_rightRows.map Grid.ofRows
private theorem box30328_29_gram353_right_eq : splitChild? row30328Orientation.signs box30328_29_gram353_run0 0 0 0 5 (124953344986881) true = box30328_29_gram353_right := by decide +kernel

private def box30328_29_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram353_left.bind (run row30328Orientation.signs 32 0xa43242717461436161503150612064a963b86587728660738653a2538253a482748253824382a3726052a8328732a632763285326532a432427163b882768765658374838653a2538253a372637287326532423171305320321063b843b882b687b3865365b086a0b37063703170823071203120b4107210a0726072b0524251a05172502150))).map Grid.toRows)
private def box30328_29_gram354_run0 : Option (Grid 12) := box30328_29_gram354_run0Rows.map Grid.ofRows
private theorem box30328_29_gram354_run0_eq : (box30328_29_gram353_left.bind (run row30328Orientation.signs 32 0xa43242717461436161503150612064a963b86587728660738653a2538253a482748253824382a3726052a8328732a632763285326532a432427163b882768765658374838653a2538253a372637287326532423171305320321063b843b882b687b3865365b086a0b37063703170823071203120b4107210a0726072b0524251a05172502150)) = box30328_29_gram354_run0 := by decide +kernel

private def box30328_29_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram354_run0.bind (run row30328Orientation.signs 32 0xa43242717461436161503150612064a963b86587728660738653a2538253a482748253824382a3726052a8328732a632763285326532a432427163b882768765658374838653))).map Grid.toRows)
private def box30328_29_gram354_run32 : Option (Grid 12) := box30328_29_gram354_run32Rows.map Grid.ofRows
private theorem box30328_29_gram354_run32_eq : (box30328_29_gram354_run0.bind (run row30328Orientation.signs 32 0xa43242717461436161503150612064a963b86587728660738653a2538253a482748253824382a3726052a8328732a632763285326532a432427163b882768765658374838653)) = box30328_29_gram354_run32 := by decide +kernel

private def box30328_29_gram354_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram354_run32.bind (run row30328Orientation.signs 3 0xa43242717461))).map Grid.toRows)
private def box30328_29_gram354_run64 : Option (Grid 12) := box30328_29_gram354_run64Rows.map Grid.ofRows
private theorem box30328_29_gram354_run64_eq : (box30328_29_gram354_run32.bind (run row30328Orientation.signs 3 0xa43242717461)) = box30328_29_gram354_run64 := by decide +kernel

private theorem box30328_29_gram354_run : box30328_29_gram353_left.bind (run row30328Orientation.signs 67 0xa43242717461436161503150612064a963b86587728660738653a2538253a482748253824382a3726052a8328732a632763285326532a432427163b882768765658374838653a2538253a372637287326532423171305320321063b843b882b687b3865365b086a0b37063703170823071203120b4107210a0726072b0524251a05172502150) = box30328_29_gram354_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0xa43242717461436161503150612064a963b86587728660738653a2538253a482748253824382a3726052a8328732a632763285326532a432427163b882768765658374838653a2538253a372637287326532423171305320321063b843b882b687b3865365b086a0b37063703170823071203120b4107210a0726072b0524251a05172502150 box30328_29_gram354_run0_eq (run_from_eq row30328Orientation.signs 32 3 0xa43242717461436161503150612064a963b86587728660738653a2538253a482748253824382a3726052a8328732a632763285326532a432427163b882768765658374838653 box30328_29_gram354_run32_eq (box30328_29_gram354_run64_eq))

def box30328_29_gram354 : Tree 12 := .close 67 0xa43242717461436161503150612064a963b86587728660738653a2538253a482748253824382a3726052a8328732a632763285326532a432427163b882768765658374838653a2538253a372637287326532423171305320321063b843b882b687b3865365b086a0b37063703170823071203120b4107210a0726072b0524251a05172502150
private theorem box30328_29_gram354_checked : box30328_29_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram353_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram354_run (by decide +kernel)

private def box30328_29_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram353_right.bind (run row30328Orientation.signs 32 0xa43242717461436161503150612064a9658772867685638560738653a2538253a4827482538243826052a8328732a63285326532427163b88276658374838672a372876287326532a43282b68653a2538253a3726372423165b086a0823031203210b0a56072b052425153703170725071502150))).map Grid.toRows)
private def box30328_29_gram355_run0 : Option (Grid 12) := box30328_29_gram355_run0Rows.map Grid.ofRows
private theorem box30328_29_gram355_run0_eq : (box30328_29_gram353_right.bind (run row30328Orientation.signs 32 0xa43242717461436161503150612064a9658772867685638560738653a2538253a4827482538243826052a8328732a63285326532427163b88276658374838672a372876287326532a43282b68653a2538253a3726372423165b086a0823031203210b0a56072b052425153703170725071502150)) = box30328_29_gram355_run0 := by decide +kernel

private def box30328_29_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram355_run0.bind (run row30328Orientation.signs 26 0xa43242717461436161503150612064a9658772867685638560738653a2538253a4827482538243826052a8328732a63285326532))).map Grid.toRows)
private def box30328_29_gram355_run32 : Option (Grid 12) := box30328_29_gram355_run32Rows.map Grid.ofRows
private theorem box30328_29_gram355_run32_eq : (box30328_29_gram355_run0.bind (run row30328Orientation.signs 26 0xa43242717461436161503150612064a9658772867685638560738653a2538253a4827482538243826052a8328732a63285326532)) = box30328_29_gram355_run32 := by decide +kernel

private theorem box30328_29_gram355_run : box30328_29_gram353_right.bind (run row30328Orientation.signs 58 0xa43242717461436161503150612064a9658772867685638560738653a2538253a4827482538243826052a8328732a63285326532427163b88276658374838672a372876287326532a43282b68653a2538253a3726372423165b086a0823031203210b0a56072b052425153703170725071502150) = box30328_29_gram355_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0xa43242717461436161503150612064a9658772867685638560738653a2538253a4827482538243826052a8328732a63285326532427163b88276658374838672a372876287326532a43282b68653a2538253a3726372423165b086a0823031203210b0a56072b052425153703170725071502150 box30328_29_gram355_run0_eq (box30328_29_gram355_run32_eq)

def box30328_29_gram355 : Tree 12 := .close 58 0xa43242717461436161503150612064a9658772867685638560738653a2538253a4827482538243826052a8328732a63285326532427163b88276658374838672a372876287326532a43282b68653a2538253a3726372423165b086a0823031203210b0a56072b052425153703170725071502150
private theorem box30328_29_gram355_checked : box30328_29_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram353_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram355_run (by decide +kernel)

def box30328_29_gram353 : Tree 12 := .split 15 0x63b886a08073a8538753a672a072607243b8a3b753b731b7b073b3707120 0 5 (124953344986881) box30328_29_gram354 box30328_29_gram355
private theorem box30328_29_gram353_checked : box30328_29_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram352_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram353_run box30328_29_gram353_left_eq box30328_29_gram353_right_eq box30328_29_gram354_checked box30328_29_gram355_checked

private def box30328_29_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram352_right.bind (run row30328Orientation.signs 29 0x605265876073873263b882768672873282b68653825363726532321063b886a0317082308073a853a672a3723172a07260723270725071507230))).map Grid.toRows)
private def box30328_29_gram356_run0 : Option (Grid 12) := box30328_29_gram356_run0Rows.map Grid.ofRows
private theorem box30328_29_gram356_run0_eq : (box30328_29_gram352_right.bind (run row30328Orientation.signs 29 0x605265876073873263b882768672873282b68653825363726532321063b886a0317082308073a853a672a3723172a07260723270725071507230)) = box30328_29_gram356_run0 := by decide +kernel

private theorem box30328_29_gram356_run : box30328_29_gram352_right.bind (run row30328Orientation.signs 29 0x605265876073873263b882768672873282b68653825363726532321063b886a0317082308073a853a672a3723172a07260723270725071507230) = box30328_29_gram356_run0 :=
  box30328_29_gram356_run0_eq

def box30328_29_gram356 : Tree 12 := .close 29 0x605265876073873263b882768672873282b68653825363726532321063b886a0317082308073a853a672a3723172a07260723270725071507230
private theorem box30328_29_gram356_checked : box30328_29_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram352_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram356_run (by decide +kernel)

def box30328_29_gram352 : Tree 12 := .split 8 0x875353b7b370b3a0a0b571a5b0a5ba75 0 7 (102453057852047) box30328_29_gram353 box30328_29_gram356
private theorem box30328_29_gram352_checked : box30328_29_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram350_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram352_run box30328_29_gram352_left_eq box30328_29_gram352_right_eq box30328_29_gram353_checked box30328_29_gram356_checked

def box30328_29_gram350 : Tree 12 := .split 16 0xb052b210b073b3a0b073a051b3a0a372a172a072b052a0513270725071502150 5 7 (-199344004237883) box30328_29_gram351 box30328_29_gram352
private theorem box30328_29_gram350_checked : box30328_29_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram349_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram350_run box30328_29_gram350_left_eq box30328_29_gram350_right_eq box30328_29_gram351_checked box30328_29_gram352_checked

private def box30328_29_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram349_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram357_run0 : Option (Grid 12) := box30328_29_gram357_run0Rows.map Grid.ofRows
private theorem box30328_29_gram357_run0_eq : (box30328_29_gram349_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram357_run0 := by decide +kernel

private theorem box30328_29_gram357_run : box30328_29_gram349_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram357_run0 :=
  box30328_29_gram357_run0_eq

def box30328_29_gram357 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram357_checked : box30328_29_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram349_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram357_run (by decide +kernel)

def box30328_29_gram349 : Tree 12 := .split 0 0x0 0 5 (130578416770589) box30328_29_gram350 box30328_29_gram357
private theorem box30328_29_gram349_checked : box30328_29_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram348_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram349_run box30328_29_gram349_left_eq box30328_29_gram349_right_eq box30328_29_gram350_checked box30328_29_gram357_checked

private def box30328_29_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram348_right.bind (run row30328Orientation.signs 32 0x876087508730763063b880b680736073865363708750652063b880b660738672873263b882b6b0738253605286a0b3a08273b0738073a8538753a6726572a3726372a0726072b352b052b27153703270725071507230))).map Grid.toRows)
private def box30328_29_gram358_run0 : Option (Grid 12) := box30328_29_gram358_run0Rows.map Grid.ofRows
private theorem box30328_29_gram358_run0_eq : (box30328_29_gram348_right.bind (run row30328Orientation.signs 32 0x876087508730763063b880b680736073865363708750652063b880b660738672873263b882b6b0738253605286a0b3a08273b0738073a8538753a6726572a3726372a0726072b352b052b27153703270725071507230)) = box30328_29_gram358_run0 := by decide +kernel

private def box30328_29_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram358_run0.bind (run row30328Orientation.signs 11 0x876087508730763063b880b680736073865363708750))).map Grid.toRows)
private def box30328_29_gram358_run32 : Option (Grid 12) := box30328_29_gram358_run32Rows.map Grid.ofRows
private theorem box30328_29_gram358_run32_eq : (box30328_29_gram358_run0.bind (run row30328Orientation.signs 11 0x876087508730763063b880b680736073865363708750)) = box30328_29_gram358_run32 := by decide +kernel

private theorem box30328_29_gram358_run : box30328_29_gram348_right.bind (run row30328Orientation.signs 43 0x876087508730763063b880b680736073865363708750652063b880b660738672873263b882b6b0738253605286a0b3a08273b0738073a8538753a6726572a3726372a0726072b352b052b27153703270725071507230) = box30328_29_gram358_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x876087508730763063b880b680736073865363708750652063b880b660738672873263b882b6b0738253605286a0b3a08273b0738073a8538753a6726572a3726372a0726072b352b052b27153703270725071507230 box30328_29_gram358_run0_eq (box30328_29_gram358_run32_eq)

def box30328_29_gram358 : Tree 12 := .close 43 0x876087508730763063b880b680736073865363708750652063b880b660738672873263b882b6b0738253605286a0b3a08273b0738073a8538753a6726572a3726372a0726072b352b052b27153703270725071507230
private theorem box30328_29_gram358_checked : box30328_29_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram348_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram358_run (by decide +kernel)

def box30328_29_gram348 : Tree 12 := .split 9 0x71a56372a0513270a8b572b5a1b5b2a5ba75 0 7 (108078129635756) box30328_29_gram349 box30328_29_gram358
theorem box30328_29_gram348_checked : box30328_29_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram347_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram348_run box30328_29_gram348_left_eq box30328_29_gram348_right_eq box30328_29_gram349_checked box30328_29_gram358_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
