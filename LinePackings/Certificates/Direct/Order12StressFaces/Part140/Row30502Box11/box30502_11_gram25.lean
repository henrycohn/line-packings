module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.Bounds

/-! # Gram checks for row 30502 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram13_right.bind (run row30502Orientation.signs 4 0x8120819398323120))).map Grid.toRows)
private def box30502_11_gram25_run0 : Option (Grid 12) := box30502_11_gram25_run0Rows.map Grid.ofRows
private theorem box30502_11_gram25_run0_eq : (box30502_11_gram13_right.bind (run row30502Orientation.signs 4 0x8120819398323120)) = box30502_11_gram25_run0 := by decide +kernel

private theorem box30502_11_gram25_run : box30502_11_gram13_right.bind (run row30502Orientation.signs 4 0x8120819398323120) = box30502_11_gram25_run0 :=
  box30502_11_gram25_run0_eq

private def box30502_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram25_run0 0 0 0 5 (188985872544159) false).map Grid.toRows)
private def box30502_11_gram25_left : Option (Grid 12) := box30502_11_gram25_leftRows.map Grid.ofRows
private theorem box30502_11_gram25_left_eq : splitChild? row30502Orientation.signs box30502_11_gram25_run0 0 0 0 5 (188985872544159) false = box30502_11_gram25_left := by decide +kernel

private def box30502_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram25_run0 0 0 0 5 (188985872544159) true).map Grid.toRows)
private def box30502_11_gram25_right : Option (Grid 12) := box30502_11_gram25_rightRows.map Grid.ofRows
private theorem box30502_11_gram25_right_eq : splitChild? row30502Orientation.signs box30502_11_gram25_run0 0 0 0 5 (188985872544159) true = box30502_11_gram25_right := by decide +kernel

private def box30502_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram25_left.bind (run row30502Orientation.signs 20 0x63b8b320b265b051b621b680b160b082b051b621b680b182b05181b2b18261528160216060522150))).map Grid.toRows)
private def box30502_11_gram26_run0 : Option (Grid 12) := box30502_11_gram26_run0Rows.map Grid.ofRows
private theorem box30502_11_gram26_run0_eq : (box30502_11_gram25_left.bind (run row30502Orientation.signs 20 0x63b8b320b265b051b621b680b160b082b051b621b680b182b05181b2b18261528160216060522150)) = box30502_11_gram26_run0 := by decide +kernel

private theorem box30502_11_gram26_run : box30502_11_gram25_left.bind (run row30502Orientation.signs 20 0x63b8b320b265b051b621b680b160b082b051b621b680b182b05181b2b18261528160216060522150) = box30502_11_gram26_run0 :=
  box30502_11_gram26_run0_eq

private def box30502_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram26_run0 0 0 2 3 (102608086506629) false).map Grid.toRows)
private def box30502_11_gram26_left : Option (Grid 12) := box30502_11_gram26_leftRows.map Grid.ofRows
private theorem box30502_11_gram26_left_eq : splitChild? row30502Orientation.signs box30502_11_gram26_run0 0 0 2 3 (102608086506629) false = box30502_11_gram26_left := by decide +kernel

private def box30502_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram26_run0 0 0 2 3 (102608086506629) true).map Grid.toRows)
private def box30502_11_gram26_right : Option (Grid 12) := box30502_11_gram26_rightRows.map Grid.ofRows
private theorem box30502_11_gram26_right_eq : splitChild? row30502Orientation.signs box30502_11_gram26_run0 0 0 2 3 (102608086506629) true = box30502_11_gram26_right := by decide +kernel

private def box30502_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram26_left.bind (run row30502Orientation.signs 32 0xb083807380b2b3828732b032b06182b0b6806180b230807381b287328761b05187b382b3b753b253b15381b2b38271607620b386b2657032b621b680b160632053203120))).map Grid.toRows)
private def box30502_11_gram27_run0 : Option (Grid 12) := box30502_11_gram27_run0Rows.map Grid.ofRows
private theorem box30502_11_gram27_run0_eq : (box30502_11_gram26_left.bind (run row30502Orientation.signs 32 0xb083807380b2b3828732b032b06182b0b6806180b230807381b287328761b05187b382b3b753b253b15381b2b38271607620b386b2657032b621b680b160632053203120)) = box30502_11_gram27_run0 := by decide +kernel

private def box30502_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram27_run0.bind (run row30502Orientation.signs 2 0xb0838073))).map Grid.toRows)
private def box30502_11_gram27_run32 : Option (Grid 12) := box30502_11_gram27_run32Rows.map Grid.ofRows
private theorem box30502_11_gram27_run32_eq : (box30502_11_gram27_run0.bind (run row30502Orientation.signs 2 0xb0838073)) = box30502_11_gram27_run32 := by decide +kernel

private theorem box30502_11_gram27_run : box30502_11_gram26_left.bind (run row30502Orientation.signs 34 0xb083807380b2b3828732b032b06182b0b6806180b230807381b287328761b05187b382b3b753b253b15381b2b38271607620b386b2657032b621b680b160632053203120) = box30502_11_gram27_run32 :=
  run_from_eq row30502Orientation.signs 32 2 0xb083807380b2b3828732b032b06182b0b6806180b230807381b287328761b05187b382b3b753b253b15381b2b38271607620b386b2657032b621b680b160632053203120 box30502_11_gram27_run0_eq (box30502_11_gram27_run32_eq)

def box30502_11_gram27 : Tree 12 := .close 34 0xb083807380b2b3828732b032b06182b0b6806180b230807381b287328761b05187b382b3b753b253b15381b2b38271607620b386b2657032b621b680b160632053203120
private theorem box30502_11_gram27_checked : box30502_11_gram27.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram27_run (by decide +kernel)

private def box30502_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram26_right.bind (run row30502Orientation.signs 8 0x4375549775327032b051b16053203120))).map Grid.toRows)
private def box30502_11_gram28_run0 : Option (Grid 12) := box30502_11_gram28_run0Rows.map Grid.ofRows
private theorem box30502_11_gram28_run0_eq : (box30502_11_gram26_right.bind (run row30502Orientation.signs 8 0x4375549775327032b051b16053203120)) = box30502_11_gram28_run0 := by decide +kernel

private theorem box30502_11_gram28_run : box30502_11_gram26_right.bind (run row30502Orientation.signs 8 0x4375549775327032b051b16053203120) = box30502_11_gram28_run0 :=
  box30502_11_gram28_run0_eq

private def box30502_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram28_run0 0 0 0 5 (179368251805385) false).map Grid.toRows)
private def box30502_11_gram28_left : Option (Grid 12) := box30502_11_gram28_leftRows.map Grid.ofRows
private theorem box30502_11_gram28_left_eq : splitChild? row30502Orientation.signs box30502_11_gram28_run0 0 0 0 5 (179368251805385) false = box30502_11_gram28_left := by decide +kernel

private def box30502_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram28_run0 0 0 0 5 (179368251805385) true).map Grid.toRows)
private def box30502_11_gram28_right : Option (Grid 12) := box30502_11_gram28_rightRows.map Grid.ofRows
private theorem box30502_11_gram28_right_eq : splitChild? row30502Orientation.signs box30502_11_gram28_run0 0 0 0 5 (179368251805385) true = box30502_11_gram28_right := by decide +kernel

private def box30502_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram28_left.bind (run row30502Orientation.signs 32 0xb2313160b23063b832b8b153b382b0518231b621b1608160316021606150b320312063b8b386b26581b2b08263526052b051b621b680b16061502150b3205320))).map Grid.toRows)
private def box30502_11_gram29_run0 : Option (Grid 12) := box30502_11_gram29_run0Rows.map Grid.ofRows
private theorem box30502_11_gram29_run0_eq : (box30502_11_gram28_left.bind (run row30502Orientation.signs 32 0xb2313160b23063b832b8b153b382b0518231b621b1608160316021606150b320312063b8b386b26581b2b08263526052b051b621b680b16061502150b3205320)) = box30502_11_gram29_run0 := by decide +kernel

private theorem box30502_11_gram29_run : box30502_11_gram28_left.bind (run row30502Orientation.signs 32 0xb2313160b23063b832b8b153b382b0518231b621b1608160316021606150b320312063b8b386b26581b2b08263526052b051b621b680b16061502150b3205320) = box30502_11_gram29_run0 :=
  box30502_11_gram29_run0_eq

def box30502_11_gram29 : Tree 12 := .close 32 0xb2313160b23063b832b8b153b382b0518231b621b1608160316021606150b320312063b8b386b26581b2b08263526052b051b621b680b16061502150b3205320
private theorem box30502_11_gram29_checked : box30502_11_gram29.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram29_run (by decide +kernel)

private def box30502_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram28_right.bind (run row30502Orientation.signs 32 0xb298b9a792b6b795b265a954a5b382b3b983b783b683b9639863b382873287618261b35154318231b6218160716031602160615076206320312063b8a597a397b3864395a375b265a974975381b2b1826352605275325431b6212150b3205320))).map Grid.toRows)
private def box30502_11_gram30_run0 : Option (Grid 12) := box30502_11_gram30_run0Rows.map Grid.ofRows
private theorem box30502_11_gram30_run0_eq : (box30502_11_gram28_right.bind (run row30502Orientation.signs 32 0xb298b9a792b6b795b265a954a5b382b3b983b783b683b9639863b382873287618261b35154318231b6218160716031602160615076206320312063b8a597a397b3864395a375b265a974975381b2b1826352605275325431b6212150b3205320)) = box30502_11_gram30_run0 := by decide +kernel

private def box30502_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram30_run0.bind (run row30502Orientation.signs 16 0xb298b9a792b6b795b265a954a5b382b3b983b783b683b9639863b38287328761))).map Grid.toRows)
private def box30502_11_gram30_run32 : Option (Grid 12) := box30502_11_gram30_run32Rows.map Grid.ofRows
private theorem box30502_11_gram30_run32_eq : (box30502_11_gram30_run0.bind (run row30502Orientation.signs 16 0xb298b9a792b6b795b265a954a5b382b3b983b783b683b9639863b38287328761)) = box30502_11_gram30_run32 := by decide +kernel

private theorem box30502_11_gram30_run : box30502_11_gram28_right.bind (run row30502Orientation.signs 48 0xb298b9a792b6b795b265a954a5b382b3b983b783b683b9639863b382873287618261b35154318231b6218160716031602160615076206320312063b8a597a397b3864395a375b265a974975381b2b1826352605275325431b6212150b3205320) = box30502_11_gram30_run32 :=
  run_from_eq row30502Orientation.signs 32 16 0xb298b9a792b6b795b265a954a5b382b3b983b783b683b9639863b382873287618261b35154318231b6218160716031602160615076206320312063b8a597a397b3864395a375b265a974975381b2b1826352605275325431b6212150b3205320 box30502_11_gram30_run0_eq (box30502_11_gram30_run32_eq)

def box30502_11_gram30 : Tree 12 := .close 48 0xb298b9a792b6b795b265a954a5b382b3b983b783b683b9639863b382873287618261b35154318231b6218160716031602160615076206320312063b8a597a397b3864395a375b265a974975381b2b1826352605275325431b6212150b3205320
private theorem box30502_11_gram30_checked : box30502_11_gram30.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram30_run (by decide +kernel)

def box30502_11_gram28 : Tree 12 := .split 8 0x4375549775327032b051b16053203120 0 5 (179368251805385) box30502_11_gram29 box30502_11_gram30
private theorem box30502_11_gram28_checked : box30502_11_gram28.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram28_run box30502_11_gram28_left_eq box30502_11_gram28_right_eq box30502_11_gram29_checked box30502_11_gram30_checked

def box30502_11_gram26 : Tree 12 := .split 20 0x63b8b320b265b051b621b680b160b082b051b621b680b182b05181b2b18261528160216060522150 2 3 (102608086506629) box30502_11_gram27 box30502_11_gram28
private theorem box30502_11_gram26_checked : box30502_11_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram26_run box30502_11_gram26_left_eq box30502_11_gram26_right_eq box30502_11_gram27_checked box30502_11_gram28_checked

private def box30502_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram25_right.bind (run row30502Orientation.signs 9 0xb051b18281b2b182b6218160216060522150))).map Grid.toRows)
private def box30502_11_gram31_run0 : Option (Grid 12) := box30502_11_gram31_run0Rows.map Grid.ofRows
private theorem box30502_11_gram31_run0_eq : (box30502_11_gram25_right.bind (run row30502Orientation.signs 9 0xb051b18281b2b182b6218160216060522150)) = box30502_11_gram31_run0 := by decide +kernel

private theorem box30502_11_gram31_run : box30502_11_gram25_right.bind (run row30502Orientation.signs 9 0xb051b18281b2b182b6218160216060522150) = box30502_11_gram31_run0 :=
  box30502_11_gram31_run0_eq

private def box30502_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram31_run0 0 0 2 3 (102608086506629) false).map Grid.toRows)
private def box30502_11_gram31_left : Option (Grid 12) := box30502_11_gram31_leftRows.map Grid.ofRows
private theorem box30502_11_gram31_left_eq : splitChild? row30502Orientation.signs box30502_11_gram31_run0 0 0 2 3 (102608086506629) false = box30502_11_gram31_left := by decide +kernel

private def box30502_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram31_run0 0 0 2 3 (102608086506629) true).map Grid.toRows)
private def box30502_11_gram31_right : Option (Grid 12) := box30502_11_gram31_rightRows.map Grid.ofRows
private theorem box30502_11_gram31_right_eq : splitChild? row30502Orientation.signs box30502_11_gram31_run0 0 0 2 3 (102608086506629) true = box30502_11_gram31_right := by decide +kernel

private def box30502_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram31_left.bind (run row30502Orientation.signs 32 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b265807381b2b382b1828761b051b621b6808160b320b265807381b2b182b0828761b68081607160617580738732876171607620753270325320))).map Grid.toRows)
private def box30502_11_gram32_run0 : Option (Grid 12) := box30502_11_gram32_run0Rows.map Grid.ofRows
private theorem box30502_11_gram32_run0_eq : (box30502_11_gram31_left.bind (run row30502Orientation.signs 32 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b265807381b2b382b1828761b051b621b6808160b320b265807381b2b182b0828761b68081607160617580738732876171607620753270325320)) = box30502_11_gram32_run0 := by decide +kernel

private def box30502_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram32_run0.bind (run row30502Orientation.signs 32 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761))).map Grid.toRows)
private def box30502_11_gram32_run32 : Option (Grid 12) := box30502_11_gram32_run32Rows.map Grid.ofRows
private theorem box30502_11_gram32_run32_eq : (box30502_11_gram32_run0.bind (run row30502Orientation.signs 32 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761)) = box30502_11_gram32_run32 := by decide +kernel

private def box30502_11_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram32_run32.bind (run row30502Orientation.signs 32 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b1607160))).map Grid.toRows)
private def box30502_11_gram32_run64 : Option (Grid 12) := box30502_11_gram32_run64Rows.map Grid.ofRows
private theorem box30502_11_gram32_run64_eq : (box30502_11_gram32_run32.bind (run row30502Orientation.signs 32 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b1607160)) = box30502_11_gram32_run64 := by decide +kernel

private def box30502_11_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram32_run64.bind (run row30502Orientation.signs 25 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b2658073))).map Grid.toRows)
private def box30502_11_gram32_run96 : Option (Grid 12) := box30502_11_gram32_run96Rows.map Grid.ofRows
private theorem box30502_11_gram32_run96_eq : (box30502_11_gram32_run64.bind (run row30502Orientation.signs 25 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b2658073)) = box30502_11_gram32_run96 := by decide +kernel

private theorem box30502_11_gram32_run : box30502_11_gram31_left.bind (run row30502Orientation.signs 121 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b265807381b2b382b1828761b051b621b6808160b320b265807381b2b182b0828761b68081607160617580738732876171607620753270325320) = box30502_11_gram32_run96 :=
  run_from_eq row30502Orientation.signs 32 89 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b265807381b2b382b1828761b051b621b6808160b320b265807381b2b182b0828761b68081607160617580738732876171607620753270325320 box30502_11_gram32_run0_eq (run_from_eq row30502Orientation.signs 32 57 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761 box30502_11_gram32_run32_eq (run_from_eq row30502Orientation.signs 32 25 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b1607160 box30502_11_gram32_run64_eq (box30502_11_gram32_run96_eq)))

private def box30502_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram32_run96 0 0 0 5 (198603493282933) false).map Grid.toRows)
private def box30502_11_gram32_left : Option (Grid 12) := box30502_11_gram32_leftRows.map Grid.ofRows
private theorem box30502_11_gram32_left_eq : splitChild? row30502Orientation.signs box30502_11_gram32_run96 0 0 0 5 (198603493282933) false = box30502_11_gram32_left := by decide +kernel

private def box30502_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram32_run96 0 0 0 5 (198603493282933) true).map Grid.toRows)
private def box30502_11_gram32_right : Option (Grid 12) := box30502_11_gram32_rightRows.map Grid.ofRows
private theorem box30502_11_gram32_right_eq : splitChild? row30502Orientation.signs box30502_11_gram32_run96 0 0 0 5 (198603493282933) true = box30502_11_gram32_right := by decide +kernel

private def box30502_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram32_left.bind (run row30502Orientation.signs 32 0x6083807380b2873263818261b061873182b0b6806180b16081607160316021606320312063b8b265807381b26052873287618261b051b621b680b1608160716061502150b320))).map Grid.toRows)
private def box30502_11_gram33_run0 : Option (Grid 12) := box30502_11_gram33_run0Rows.map Grid.ofRows
private theorem box30502_11_gram33_run0_eq : (box30502_11_gram32_left.bind (run row30502Orientation.signs 32 0x6083807380b2873263818261b061873182b0b6806180b16081607160316021606320312063b8b265807381b26052873287618261b051b621b680b1608160716061502150b320)) = box30502_11_gram33_run0 := by decide +kernel

private def box30502_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram33_run0.bind (run row30502Orientation.signs 3 0x6083807380b2))).map Grid.toRows)
private def box30502_11_gram33_run32 : Option (Grid 12) := box30502_11_gram33_run32Rows.map Grid.ofRows
private theorem box30502_11_gram33_run32_eq : (box30502_11_gram33_run0.bind (run row30502Orientation.signs 3 0x6083807380b2)) = box30502_11_gram33_run32 := by decide +kernel

private theorem box30502_11_gram33_run : box30502_11_gram32_left.bind (run row30502Orientation.signs 35 0x6083807380b2873263818261b061873182b0b6806180b16081607160316021606320312063b8b265807381b26052873287618261b051b621b680b1608160716061502150b320) = box30502_11_gram33_run32 :=
  run_from_eq row30502Orientation.signs 32 3 0x6083807380b2873263818261b061873182b0b6806180b16081607160316021606320312063b8b265807381b26052873287618261b051b621b680b1608160716061502150b320 box30502_11_gram33_run0_eq (box30502_11_gram33_run32_eq)

def box30502_11_gram33 : Tree 12 := .close 35 0x6083807380b2873263818261b061873182b0b6806180b16081607160316021606320312063b8b265807381b26052873287618261b051b621b680b1608160716061502150b320
private theorem box30502_11_gram33_checked : box30502_11_gram33.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram33_run (by decide +kernel)

private def box30502_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram32_right.bind (run row30502Orientation.signs 32 0x216561b321b3b68331b2b382b1828261b351b621b160816031602160632063b8318661b5b265b065807381b2b16263526052873287618261b621b680b160816071602150b3205320))).map Grid.toRows)
private def box30502_11_gram34_run0 : Option (Grid 12) := box30502_11_gram34_run0Rows.map Grid.ofRows
private theorem box30502_11_gram34_run0_eq : (box30502_11_gram32_right.bind (run row30502Orientation.signs 32 0x216561b321b3b68331b2b382b1828261b351b621b160816031602160632063b8318661b5b265b065807381b2b16263526052873287618261b621b680b160816071602150b3205320)) = box30502_11_gram34_run0 := by decide +kernel

private def box30502_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram34_run0.bind (run row30502Orientation.signs 4 0x216561b321b3b683))).map Grid.toRows)
private def box30502_11_gram34_run32 : Option (Grid 12) := box30502_11_gram34_run32Rows.map Grid.ofRows
private theorem box30502_11_gram34_run32_eq : (box30502_11_gram34_run0.bind (run row30502Orientation.signs 4 0x216561b321b3b683)) = box30502_11_gram34_run32 := by decide +kernel

private theorem box30502_11_gram34_run : box30502_11_gram32_right.bind (run row30502Orientation.signs 36 0x216561b321b3b68331b2b382b1828261b351b621b160816031602160632063b8318661b5b265b065807381b2b16263526052873287618261b621b680b160816071602150b3205320) = box30502_11_gram34_run32 :=
  run_from_eq row30502Orientation.signs 32 4 0x216561b321b3b68331b2b382b1828261b351b621b160816031602160632063b8318661b5b265b065807381b2b16263526052873287618261b621b680b160816071602150b3205320 box30502_11_gram34_run0_eq (box30502_11_gram34_run32_eq)

def box30502_11_gram34 : Tree 12 := .close 36 0x216561b321b3b68331b2b382b1828261b351b621b160816031602160632063b8318661b5b265b065807381b2b16263526052873287618261b621b680b160816071602150b3205320
private theorem box30502_11_gram34_checked : box30502_11_gram34.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram34_run (by decide +kernel)

def box30502_11_gram32 : Tree 12 := .split 121 0x61b5b265807381b2b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b16061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b061b621b680b160716061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b265807381b2b382b1828761b051b621b6808160b320b265807381b2b182b0828761b68081607160617580738732876171607620753270325320 0 5 (198603493282933) box30502_11_gram33 box30502_11_gram34
private theorem box30502_11_gram32_checked : box30502_11_gram32.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram32_run box30502_11_gram32_left_eq box30502_11_gram32_right_eq box30502_11_gram33_checked box30502_11_gram34_checked

private def box30502_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram31_right.bind (run row30502Orientation.signs 32 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160807381b2b182876181607160617580738761716076208732753270325320))).map Grid.toRows)
private def box30502_11_gram35_run0 : Option (Grid 12) := box30502_11_gram35_run0Rows.map Grid.ofRows
private theorem box30502_11_gram35_run0_eq : (box30502_11_gram31_right.bind (run row30502Orientation.signs 32 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160807381b2b182876181607160617580738761716076208732753270325320)) = box30502_11_gram35_run0 := by decide +kernel

private def box30502_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram35_run0.bind (run row30502Orientation.signs 32 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2))).map Grid.toRows)
private def box30502_11_gram35_run32 : Option (Grid 12) := box30502_11_gram35_run32Rows.map Grid.ofRows
private theorem box30502_11_gram35_run32_eq : (box30502_11_gram35_run0.bind (run row30502Orientation.signs 32 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2)) = box30502_11_gram35_run32 := by decide +kernel

private def box30502_11_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram35_run32.bind (run row30502Orientation.signs 32 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2))).map Grid.toRows)
private def box30502_11_gram35_run64 : Option (Grid 12) := box30502_11_gram35_run64Rows.map Grid.ofRows
private theorem box30502_11_gram35_run64_eq : (box30502_11_gram35_run32.bind (run row30502Orientation.signs 32 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2)) = box30502_11_gram35_run64 := by decide +kernel

private def box30502_11_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram35_run64.bind (run row30502Orientation.signs 4 0xb265807381b2b182))).map Grid.toRows)
private def box30502_11_gram35_run96 : Option (Grid 12) := box30502_11_gram35_run96Rows.map Grid.ofRows
private theorem box30502_11_gram35_run96_eq : (box30502_11_gram35_run64.bind (run row30502Orientation.signs 4 0xb265807381b2b182)) = box30502_11_gram35_run96 := by decide +kernel

private theorem box30502_11_gram35_run : box30502_11_gram31_right.bind (run row30502Orientation.signs 100 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160807381b2b182876181607160617580738761716076208732753270325320) = box30502_11_gram35_run96 :=
  run_from_eq row30502Orientation.signs 32 68 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160807381b2b182876181607160617580738761716076208732753270325320 box30502_11_gram35_run0_eq (run_from_eq row30502Orientation.signs 32 36 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2 box30502_11_gram35_run32_eq (run_from_eq row30502Orientation.signs 32 4 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2 box30502_11_gram35_run64_eq (box30502_11_gram35_run96_eq)))

private def box30502_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram35_run96 0 0 0 5 (198603493282933) false).map Grid.toRows)
private def box30502_11_gram35_left : Option (Grid 12) := box30502_11_gram35_leftRows.map Grid.ofRows
private theorem box30502_11_gram35_left_eq : splitChild? row30502Orientation.signs box30502_11_gram35_run96 0 0 0 5 (198603493282933) false = box30502_11_gram35_left := by decide +kernel

private def box30502_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram35_run96 0 0 0 5 (198603493282933) true).map Grid.toRows)
private def box30502_11_gram35_right : Option (Grid 12) := box30502_11_gram35_rightRows.map Grid.ofRows
private theorem box30502_11_gram35_right_eq : splitChild? row30502Orientation.signs box30502_11_gram35_run96 0 0 0 5 (198603493282933) true = box30502_11_gram35_right := by decide +kernel

private def box30502_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram35_left.bind (run row30502Orientation.signs 32 0x603263818160316063b8318661b5807381b2b162873282b187618261b621b680b16081607160216061507620b320632063b8b086b265807381b2b182605287328761b051b621b6808160716061502150b320))).map Grid.toRows)
private def box30502_11_gram36_run0 : Option (Grid 12) := box30502_11_gram36_run0Rows.map Grid.ofRows
private theorem box30502_11_gram36_run0_eq : (box30502_11_gram35_left.bind (run row30502Orientation.signs 32 0x603263818160316063b8318661b5807381b2b162873282b187618261b621b680b16081607160216061507620b320632063b8b086b265807381b2b182605287328761b051b621b6808160716061502150b320)) = box30502_11_gram36_run0 := by decide +kernel

private def box30502_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram36_run0.bind (run row30502Orientation.signs 9 0x603263818160316063b8318661b5807381b2))).map Grid.toRows)
private def box30502_11_gram36_run32 : Option (Grid 12) := box30502_11_gram36_run32Rows.map Grid.ofRows
private theorem box30502_11_gram36_run32_eq : (box30502_11_gram36_run0.bind (run row30502Orientation.signs 9 0x603263818160316063b8318661b5807381b2)) = box30502_11_gram36_run32 := by decide +kernel

private theorem box30502_11_gram36_run : box30502_11_gram35_left.bind (run row30502Orientation.signs 41 0x603263818160316063b8318661b5807381b2b162873282b187618261b621b680b16081607160216061507620b320632063b8b086b265807381b2b182605287328761b051b621b6808160716061502150b320) = box30502_11_gram36_run32 :=
  run_from_eq row30502Orientation.signs 32 9 0x603263818160316063b8318661b5807381b2b162873282b187618261b621b680b16081607160216061507620b320632063b8b086b265807381b2b182605287328761b051b621b6808160716061502150b320 box30502_11_gram36_run0_eq (box30502_11_gram36_run32_eq)

def box30502_11_gram36 : Tree 12 := .close 41 0x603263818160316063b8318661b5807381b2b162873282b187618261b621b680b16081607160216061507620b320632063b8b086b265807381b2b182605287328761b051b621b6808160716061502150b320
private theorem box30502_11_gram36_checked : box30502_11_gram36.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram36_run (by decide +kernel)

private def box30502_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram35_right.bind (run row30502Orientation.signs 28 0x2083807380b2873282b1b2818261b061b680618081608073b15381b2b382873287618261b320312061b5b26581b2b1826052b62121505320))).map Grid.toRows)
private def box30502_11_gram37_run0 : Option (Grid 12) := box30502_11_gram37_run0Rows.map Grid.ofRows
private theorem box30502_11_gram37_run0_eq : (box30502_11_gram35_right.bind (run row30502Orientation.signs 28 0x2083807380b2873282b1b2818261b061b680618081608073b15381b2b382873287618261b320312061b5b26581b2b1826052b62121505320)) = box30502_11_gram37_run0 := by decide +kernel

private theorem box30502_11_gram37_run : box30502_11_gram35_right.bind (run row30502Orientation.signs 28 0x2083807380b2873282b1b2818261b061b680618081608073b15381b2b382873287618261b320312061b5b26581b2b1826052b62121505320) = box30502_11_gram37_run0 :=
  box30502_11_gram37_run0_eq

def box30502_11_gram37 : Tree 12 := .close 28 0x2083807380b2873282b1b2818261b061b680618081608073b15381b2b382873287618261b320312061b5b26581b2b1826052b62121505320
private theorem box30502_11_gram37_checked : box30502_11_gram37.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram37_run (by decide +kernel)

def box30502_11_gram35 : Tree 12 := .split 100 0xb265807381b2b182b0828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160807381b2b182876181607160617580738761716076208732753270325320 0 5 (198603493282933) box30502_11_gram36 box30502_11_gram37
private theorem box30502_11_gram35_checked : box30502_11_gram35.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram35_run box30502_11_gram35_left_eq box30502_11_gram35_right_eq box30502_11_gram36_checked box30502_11_gram37_checked

def box30502_11_gram31 : Tree 12 := .split 9 0xb051b18281b2b182b6218160216060522150 2 3 (102608086506629) box30502_11_gram32 box30502_11_gram35
private theorem box30502_11_gram31_checked : box30502_11_gram31.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram31_run box30502_11_gram31_left_eq box30502_11_gram31_right_eq box30502_11_gram32_checked box30502_11_gram35_checked

def box30502_11_gram25 : Tree 12 := .split 4 0x8120819398323120 0 5 (188985872544159) box30502_11_gram26 box30502_11_gram31
theorem box30502_11_gram25_checked : box30502_11_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram25_run box30502_11_gram25_left_eq box30502_11_gram25_right_eq box30502_11_gram26_checked box30502_11_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
