module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram205_left.bind (run row30328Orientation.signs 6 0xb052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram206_run0 : Option (Grid 12) := box30328_23_gram206_run0Rows.map Grid.ofRows
private theorem box30328_23_gram206_run0_eq : (box30328_23_gram205_left.bind (run row30328Orientation.signs 6 0xb052a05172b5a1b5b2a5ba75)) = box30328_23_gram206_run0 := by decide +kernel

private theorem box30328_23_gram206_run : box30328_23_gram205_left.bind (run row30328Orientation.signs 6 0xb052a05172b5a1b5b2a5ba75) = box30328_23_gram206_run0 :=
  box30328_23_gram206_run0_eq

private def box30328_23_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram206_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram206_left : Option (Grid 12) := box30328_23_gram206_leftRows.map Grid.ofRows
private theorem box30328_23_gram206_left_eq : splitChild? row30328Orientation.signs box30328_23_gram206_run0 0 0 0 7 (105745263104631) false = box30328_23_gram206_left := by decide +kernel

private def box30328_23_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram206_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram206_right : Option (Grid 12) := box30328_23_gram206_rightRows.map Grid.ofRows
private theorem box30328_23_gram206_right_eq : splitChild? row30328Orientation.signs box30328_23_gram206_run0 0 0 0 7 (105745263104631) true = box30328_23_gram206_right := by decide +kernel

private def box30328_23_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram206_left.bind (run row30328Orientation.signs 32 0xb073b3a0b2a072a071a5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a051a1b0b3a0b073a372a072b3a072a03270b073a372a072b3a072a0b3a7a372a0723270))).map Grid.toRows)
private def box30328_23_gram207_run0 : Option (Grid 12) := box30328_23_gram207_run0Rows.map Grid.ofRows
private theorem box30328_23_gram207_run0_eq : (box30328_23_gram206_left.bind (run row30328Orientation.signs 32 0xb073b3a0b2a072a071a5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a051a1b0b3a0b073a372a072b3a072a03270b073a372a072b3a072a0b3a7a372a0723270)) = box30328_23_gram207_run0 := by decide +kernel

private def box30328_23_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram207_run0.bind (run row30328Orientation.signs 10 0xb073b3a0b2a072a071a5b073a072b052a051a1b0))).map Grid.toRows)
private def box30328_23_gram207_run32 : Option (Grid 12) := box30328_23_gram207_run32Rows.map Grid.ofRows
private theorem box30328_23_gram207_run32_eq : (box30328_23_gram207_run0.bind (run row30328Orientation.signs 10 0xb073b3a0b2a072a071a5b073a072b052a051a1b0)) = box30328_23_gram207_run32 := by decide +kernel

private theorem box30328_23_gram207_run : box30328_23_gram206_left.bind (run row30328Orientation.signs 42 0xb073b3a0b2a072a071a5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a051a1b0b3a0b073a372a072b3a072a03270b073a372a072b3a072a0b3a7a372a0723270) = box30328_23_gram207_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xb073b3a0b2a072a071a5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a051a1b0b3a0b073a372a072b3a072a03270b073a372a072b3a072a0b3a7a372a0723270 box30328_23_gram207_run0_eq (box30328_23_gram207_run32_eq)

private def box30328_23_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram207_run32 0 0 0 5 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram207_left : Option (Grid 12) := box30328_23_gram207_leftRows.map Grid.ofRows
private theorem box30328_23_gram207_left_eq : splitChild? row30328Orientation.signs box30328_23_gram207_run32 0 0 0 5 (128517674419536) false = box30328_23_gram207_left := by decide +kernel

private def box30328_23_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram207_run32 0 0 0 5 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram207_right : Option (Grid 12) := box30328_23_gram207_rightRows.map Grid.ofRows
private theorem box30328_23_gram207_right_eq : splitChild? row30328Orientation.signs box30328_23_gram207_run32 0 0 0 5 (128517674419536) true = box30328_23_gram207_right := by decide +kernel

private def box30328_23_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram207_left.bind (run row30328Orientation.signs 15 0x71b0b37043b8b073b370b250b073b3a03120a372b052a051a1b032702150))).map Grid.toRows)
private def box30328_23_gram208_run0 : Option (Grid 12) := box30328_23_gram208_run0Rows.map Grid.ofRows
private theorem box30328_23_gram208_run0_eq : (box30328_23_gram207_left.bind (run row30328Orientation.signs 15 0x71b0b37043b8b073b370b250b073b3a03120a372b052a051a1b032702150)) = box30328_23_gram208_run0 := by decide +kernel

private theorem box30328_23_gram208_run : box30328_23_gram207_left.bind (run row30328Orientation.signs 15 0x71b0b37043b8b073b370b250b073b3a03120a372b052a051a1b032702150) = box30328_23_gram208_run0 :=
  box30328_23_gram208_run0_eq

private def box30328_23_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram208_run0 0 0 5 7 (-197838748888387) false).map Grid.toRows)
private def box30328_23_gram208_left : Option (Grid 12) := box30328_23_gram208_leftRows.map Grid.ofRows
private theorem box30328_23_gram208_left_eq : splitChild? row30328Orientation.signs box30328_23_gram208_run0 0 0 5 7 (-197838748888387) false = box30328_23_gram208_left := by decide +kernel

private def box30328_23_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram208_run0 0 0 5 7 (-197838748888387) true).map Grid.toRows)
private def box30328_23_gram208_right : Option (Grid 12) := box30328_23_gram208_rightRows.map Grid.ofRows
private theorem box30328_23_gram208_right_eq : splitChild? row30328Orientation.signs box30328_23_gram208_run0 0 0 5 7 (-197838748888387) true = box30328_23_gram208_right := by decide +kernel

private def box30328_23_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram208_left.bind (run row30328Orientation.signs 28 0x86baa853a37232a0a37232a0a37232a0a37232a08073875365a2a37274b1a6b032a053b731b7a8b5a0b571a5ba75a672a372607232707250))).map Grid.toRows)
private def box30328_23_gram209_run0 : Option (Grid 12) := box30328_23_gram209_run0Rows.map Grid.ofRows
private theorem box30328_23_gram209_run0_eq : (box30328_23_gram208_left.bind (run row30328Orientation.signs 28 0x86baa853a37232a0a37232a0a37232a0a37232a08073875365a2a37274b1a6b032a053b731b7a8b5a0b571a5ba75a672a372607232707250)) = box30328_23_gram209_run0 := by decide +kernel

private theorem box30328_23_gram209_run : box30328_23_gram208_left.bind (run row30328Orientation.signs 28 0x86baa853a37232a0a37232a0a37232a0a37232a08073875365a2a37274b1a6b032a053b731b7a8b5a0b571a5ba75a672a372607232707250) = box30328_23_gram209_run0 :=
  box30328_23_gram209_run0_eq

private def box30328_23_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram209_run0 0 0 0 7 (100052160275904) false).map Grid.toRows)
private def box30328_23_gram209_left : Option (Grid 12) := box30328_23_gram209_leftRows.map Grid.ofRows
private theorem box30328_23_gram209_left_eq : splitChild? row30328Orientation.signs box30328_23_gram209_run0 0 0 0 7 (100052160275904) false = box30328_23_gram209_left := by decide +kernel

private def box30328_23_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram209_run0 0 0 0 7 (100052160275904) true).map Grid.toRows)
private def box30328_23_gram209_right : Option (Grid 12) := box30328_23_gram209_rightRows.map Grid.ofRows
private theorem box30328_23_gram209_right_eq : splitChild? row30328Orientation.signs box30328_23_gram209_run0 0 0 0 7 (100052160275904) true = box30328_23_gram209_right := by decide +kernel

private def box30328_23_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram209_left.bind (run row30328Orientation.signs 32 0x92749264726464a342a34263a653a25397a274a243a253824382a672a372a43264324271746143616431423161b074806370315087306520612064a963b892a6827687658073607372638653a253538243826372607280528732a632763285326532a432427163b8827665837483a25382538672a3728762873243b853b782b68653a2538253a3726372423165b086a0b370b4104210321063b853b7b073657260724031b3703170725071508230))).map Grid.toRows)
private def box30328_23_gram210_run0 : Option (Grid 12) := box30328_23_gram210_run0Rows.map Grid.ofRows
private theorem box30328_23_gram210_run0_eq : (box30328_23_gram209_left.bind (run row30328Orientation.signs 32 0x92749264726464a342a34263a653a25397a274a243a253824382a672a372a43264324271746143616431423161b074806370315087306520612064a963b892a6827687658073607372638653a253538243826372607280528732a632763285326532a432427163b8827665837483a25382538672a3728762873243b853b782b68653a2538253a3726372423165b086a0b370b4104210321063b853b7b073657260724031b3703170725071508230)) = box30328_23_gram210_run0 := by decide +kernel

private def box30328_23_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram210_run0.bind (run row30328Orientation.signs 32 0x92749264726464a342a34263a653a25397a274a243a253824382a672a372a43264324271746143616431423161b074806370315087306520612064a963b892a6827687658073607372638653a253538243826372607280528732a632763285326532a432427163b8827665837483))).map Grid.toRows)
private def box30328_23_gram210_run32 : Option (Grid 12) := box30328_23_gram210_run32Rows.map Grid.ofRows
private theorem box30328_23_gram210_run32_eq : (box30328_23_gram210_run0.bind (run row30328Orientation.signs 32 0x92749264726464a342a34263a653a25397a274a243a253824382a672a372a43264324271746143616431423161b074806370315087306520612064a963b892a6827687658073607372638653a253538243826372607280528732a632763285326532a432427163b8827665837483)) = box30328_23_gram210_run32 := by decide +kernel

private def box30328_23_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram210_run32.bind (run row30328Orientation.signs 23 0x92749264726464a342a34263a653a25397a274a243a253824382a672a372a43264324271746143616431423161b0))).map Grid.toRows)
private def box30328_23_gram210_run64 : Option (Grid 12) := box30328_23_gram210_run64Rows.map Grid.ofRows
private theorem box30328_23_gram210_run64_eq : (box30328_23_gram210_run32.bind (run row30328Orientation.signs 23 0x92749264726464a342a34263a653a25397a274a243a253824382a672a372a43264324271746143616431423161b0)) = box30328_23_gram210_run64 := by decide +kernel

private theorem box30328_23_gram210_run : box30328_23_gram209_left.bind (run row30328Orientation.signs 87 0x92749264726464a342a34263a653a25397a274a243a253824382a672a372a43264324271746143616431423161b074806370315087306520612064a963b892a6827687658073607372638653a253538243826372607280528732a632763285326532a432427163b8827665837483a25382538672a3728762873243b853b782b68653a2538253a3726372423165b086a0b370b4104210321063b853b7b073657260724031b3703170725071508230) = box30328_23_gram210_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x92749264726464a342a34263a653a25397a274a243a253824382a672a372a43264324271746143616431423161b074806370315087306520612064a963b892a6827687658073607372638653a253538243826372607280528732a632763285326532a432427163b8827665837483a25382538672a3728762873243b853b782b68653a2538253a3726372423165b086a0b370b4104210321063b853b7b073657260724031b3703170725071508230 box30328_23_gram210_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x92749264726464a342a34263a653a25397a274a243a253824382a672a372a43264324271746143616431423161b074806370315087306520612064a963b892a6827687658073607372638653a253538243826372607280528732a632763285326532a432427163b8827665837483 box30328_23_gram210_run32_eq (box30328_23_gram210_run64_eq))

def box30328_23_gram210 : Tree 12 := .close 87 0x92749264726464a342a34263a653a25397a274a243a253824382a672a372a43264324271746143616431423161b074806370315087306520612064a963b892a6827687658073607372638653a253538243826372607280528732a632763285326532a432427163b8827665837483a25382538672a3728762873243b853b782b68653a2538253a3726372423165b086a0b370b4104210321063b853b7b073657260724031b3703170725071508230
private theorem box30328_23_gram210_checked : box30328_23_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram209_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram210_run (by decide +kernel)

private def box30328_23_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram209_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram211_run0 : Option (Grid 12) := box30328_23_gram211_run0Rows.map Grid.ofRows
private theorem box30328_23_gram211_run0_eq : (box30328_23_gram209_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram211_run0 := by decide +kernel

private theorem box30328_23_gram211_run : box30328_23_gram209_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram211_run0 :=
  box30328_23_gram211_run0_eq

def box30328_23_gram211 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram211_checked : box30328_23_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram209_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram211_run (by decide +kernel)

def box30328_23_gram209 : Tree 12 := .split 28 0x86baa853a37232a0a37232a0a37232a0a37232a08073875365a2a37274b1a6b032a053b731b7a8b5a0b571a5ba75a672a372607232707250 0 7 (100052160275904) box30328_23_gram210 box30328_23_gram211
private theorem box30328_23_gram209_checked : box30328_23_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram208_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram209_run box30328_23_gram209_left_eq box30328_23_gram209_right_eq box30328_23_gram210_checked box30328_23_gram211_checked

private def box30328_23_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram208_right.bind (run row30328Orientation.signs 32 0x7320728632767685638572856583865382535382637287328532653263b8827672638672873263b882b6865365b086a063b8a85365a2a672a3726372607272a086baa853a2538253a3728230321080738753317053b731b7a8b572b5a0b571a5ba75))).map Grid.toRows)
private def box30328_23_gram212_run0 : Option (Grid 12) := box30328_23_gram212_run0Rows.map Grid.ofRows
private theorem box30328_23_gram212_run0_eq : (box30328_23_gram208_right.bind (run row30328Orientation.signs 32 0x7320728632767685638572856583865382535382637287328532653263b8827672638672873263b882b6865365b086a063b8a85365a2a672a3726372607272a086baa853a2538253a3728230321080738753317053b731b7a8b572b5a0b571a5ba75)) = box30328_23_gram212_run0 := by decide +kernel

private def box30328_23_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram212_run0.bind (run row30328Orientation.signs 17 0x7320728632767685638572856583865382535382637287328532653263b882767263))).map Grid.toRows)
private def box30328_23_gram212_run32 : Option (Grid 12) := box30328_23_gram212_run32Rows.map Grid.ofRows
private theorem box30328_23_gram212_run32_eq : (box30328_23_gram212_run0.bind (run row30328Orientation.signs 17 0x7320728632767685638572856583865382535382637287328532653263b882767263)) = box30328_23_gram212_run32 := by decide +kernel

private theorem box30328_23_gram212_run : box30328_23_gram208_right.bind (run row30328Orientation.signs 49 0x7320728632767685638572856583865382535382637287328532653263b8827672638672873263b882b6865365b086a063b8a85365a2a672a3726372607272a086baa853a2538253a3728230321080738753317053b731b7a8b572b5a0b571a5ba75) = box30328_23_gram212_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x7320728632767685638572856583865382535382637287328532653263b8827672638672873263b882b6865365b086a063b8a85365a2a672a3726372607272a086baa853a2538253a3728230321080738753317053b731b7a8b572b5a0b571a5ba75 box30328_23_gram212_run0_eq (box30328_23_gram212_run32_eq)

def box30328_23_gram212 : Tree 12 := .close 49 0x7320728632767685638572856583865382535382637287328532653263b8827672638672873263b882b6865365b086a063b8a85365a2a672a3726372607272a086baa853a2538253a3728230321080738753317053b731b7a8b572b5a0b571a5ba75
private theorem box30328_23_gram212_checked : box30328_23_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram208_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram212_run (by decide +kernel)

def box30328_23_gram208 : Tree 12 := .split 15 0x71b0b37043b8b073b370b250b073b3a03120a372b052a051a1b032702150 5 7 (-197838748888387) box30328_23_gram209 box30328_23_gram212
private theorem box30328_23_gram208_checked : box30328_23_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram207_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram208_run box30328_23_gram208_left_eq box30328_23_gram208_right_eq box30328_23_gram209_checked box30328_23_gram212_checked

private def box30328_23_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram207_right.bind (run row30328Orientation.signs 11 0xb370b073b3a0a372b052a051a1b03270725071502150))).map Grid.toRows)
private def box30328_23_gram213_run0 : Option (Grid 12) := box30328_23_gram213_run0Rows.map Grid.ofRows
private theorem box30328_23_gram213_run0_eq : (box30328_23_gram207_right.bind (run row30328Orientation.signs 11 0xb370b073b3a0a372b052a051a1b03270725071502150)) = box30328_23_gram213_run0 := by decide +kernel

private theorem box30328_23_gram213_run : box30328_23_gram207_right.bind (run row30328Orientation.signs 11 0xb370b073b3a0a372b052a051a1b03270725071502150) = box30328_23_gram213_run0 :=
  box30328_23_gram213_run0_eq

private def box30328_23_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram213_run0 0 0 5 7 (-197838748888387) false).map Grid.toRows)
private def box30328_23_gram213_left : Option (Grid 12) := box30328_23_gram213_leftRows.map Grid.ofRows
private theorem box30328_23_gram213_left_eq : splitChild? row30328Orientation.signs box30328_23_gram213_run0 0 0 5 7 (-197838748888387) false = box30328_23_gram213_left := by decide +kernel

private def box30328_23_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram213_run0 0 0 5 7 (-197838748888387) true).map Grid.toRows)
private def box30328_23_gram213_right : Option (Grid 12) := box30328_23_gram213_rightRows.map Grid.ofRows
private theorem box30328_23_gram213_right_eq : splitChild? row30328Orientation.signs box30328_23_gram213_run0 0 0 5 7 (-197838748888387) true = box30328_23_gram213_right := by decide +kernel

private def box30328_23_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram213_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram214_run0 : Option (Grid 12) := box30328_23_gram214_run0Rows.map Grid.ofRows
private theorem box30328_23_gram214_run0_eq : (box30328_23_gram213_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram214_run0 := by decide +kernel

private theorem box30328_23_gram214_run : box30328_23_gram213_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram214_run0 :=
  box30328_23_gram214_run0_eq

def box30328_23_gram214 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram214_checked : box30328_23_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram213_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram214_run (by decide +kernel)

private def box30328_23_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram213_right.bind (run row30328Orientation.signs 32 0x876587306520658780736073805260528732853287b063b86587827686728052873282b672b586536532b2a063b865a2a6b086a08073a8538753a2538253a672a372637260728230321053b772b580738753b2a0b370317053b731b7a8b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_23_gram215_run0 : Option (Grid 12) := box30328_23_gram215_run0Rows.map Grid.ofRows
private theorem box30328_23_gram215_run0_eq : (box30328_23_gram213_right.bind (run row30328Orientation.signs 32 0x876587306520658780736073805260528732853287b063b86587827686728052873282b672b586536532b2a063b865a2a6b086a08073a8538753a2538253a672a372637260728230321053b772b580738753b2a0b370317053b731b7a8b5a0b571a5b0a5ba75)) = box30328_23_gram215_run0 := by decide +kernel

private def box30328_23_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram215_run0.bind (run row30328Orientation.signs 19 0x876587306520658780736073805260528732853287b063b86587827686728052873282b672b5))).map Grid.toRows)
private def box30328_23_gram215_run32 : Option (Grid 12) := box30328_23_gram215_run32Rows.map Grid.ofRows
private theorem box30328_23_gram215_run32_eq : (box30328_23_gram215_run0.bind (run row30328Orientation.signs 19 0x876587306520658780736073805260528732853287b063b86587827686728052873282b672b5)) = box30328_23_gram215_run32 := by decide +kernel

private theorem box30328_23_gram215_run : box30328_23_gram213_right.bind (run row30328Orientation.signs 51 0x876587306520658780736073805260528732853287b063b86587827686728052873282b672b586536532b2a063b865a2a6b086a08073a8538753a2538253a672a372637260728230321053b772b580738753b2a0b370317053b731b7a8b5a0b571a5b0a5ba75) = box30328_23_gram215_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x876587306520658780736073805260528732853287b063b86587827686728052873282b672b586536532b2a063b865a2a6b086a08073a8538753a2538253a672a372637260728230321053b772b580738753b2a0b370317053b731b7a8b5a0b571a5b0a5ba75 box30328_23_gram215_run0_eq (box30328_23_gram215_run32_eq)

def box30328_23_gram215 : Tree 12 := .close 51 0x876587306520658780736073805260528732853287b063b86587827686728052873282b672b586536532b2a063b865a2a6b086a08073a8538753a2538253a672a372637260728230321053b772b580738753b2a0b370317053b731b7a8b5a0b571a5b0a5ba75
private theorem box30328_23_gram215_checked : box30328_23_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram213_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram215_run (by decide +kernel)

def box30328_23_gram213 : Tree 12 := .split 11 0xb370b073b3a0a372b052a051a1b03270725071502150 5 7 (-197838748888387) box30328_23_gram214 box30328_23_gram215
private theorem box30328_23_gram213_checked : box30328_23_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram207_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram213_run box30328_23_gram213_left_eq box30328_23_gram213_right_eq box30328_23_gram214_checked box30328_23_gram215_checked

def box30328_23_gram207 : Tree 12 := .split 42 0xb073b3a0b2a072a071a5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a051a1b0b3a0b073a372a072b3a072a03270b073a372a072b3a072a0b3a7a372a0723270 0 5 (128517674419536) box30328_23_gram208 box30328_23_gram213
private theorem box30328_23_gram207_checked : box30328_23_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram206_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram207_run box30328_23_gram207_left_eq box30328_23_gram207_right_eq box30328_23_gram208_checked box30328_23_gram213_checked

private def box30328_23_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram206_right.bind (run row30328Orientation.signs 14 0xb073b370b073b052a1b0b3a0b2a0b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_23_gram216_run0 : Option (Grid 12) := box30328_23_gram216_run0Rows.map Grid.ofRows
private theorem box30328_23_gram216_run0_eq : (box30328_23_gram206_right.bind (run row30328Orientation.signs 14 0xb073b370b073b052a1b0b3a0b2a0b073b3a2a372a072327072507230)) = box30328_23_gram216_run0 := by decide +kernel

private theorem box30328_23_gram216_run : box30328_23_gram206_right.bind (run row30328Orientation.signs 14 0xb073b370b073b052a1b0b3a0b2a0b073b3a2a372a072327072507230) = box30328_23_gram216_run0 :=
  box30328_23_gram216_run0_eq

private def box30328_23_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram216_run0 0 0 0 5 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram216_left : Option (Grid 12) := box30328_23_gram216_leftRows.map Grid.ofRows
private theorem box30328_23_gram216_left_eq : splitChild? row30328Orientation.signs box30328_23_gram216_run0 0 0 0 5 (128517674419536) false = box30328_23_gram216_left := by decide +kernel

private def box30328_23_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram216_run0 0 0 0 5 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram216_right : Option (Grid 12) := box30328_23_gram216_rightRows.map Grid.ofRows
private theorem box30328_23_gram216_right_eq : splitChild? row30328Orientation.signs box30328_23_gram216_run0 0 0 0 5 (128517674419536) true = box30328_23_gram216_right := by decide +kernel

private def box30328_23_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram216_left.bind (run row30328Orientation.signs 22 0xa37232a0a37265a032a072b5a672a372a072605232a0b370b25072b56572a372a072b052a051b25072502150))).map Grid.toRows)
private def box30328_23_gram217_run0 : Option (Grid 12) := box30328_23_gram217_run0Rows.map Grid.ofRows
private theorem box30328_23_gram217_run0_eq : (box30328_23_gram216_left.bind (run row30328Orientation.signs 22 0xa37232a0a37265a032a072b5a672a372a072605232a0b370b25072b56572a372a072b052a051b25072502150)) = box30328_23_gram217_run0 := by decide +kernel

private theorem box30328_23_gram217_run : box30328_23_gram216_left.bind (run row30328Orientation.signs 22 0xa37232a0a37265a032a072b5a672a372a072605232a0b370b25072b56572a372a072b052a051b25072502150) = box30328_23_gram217_run0 :=
  box30328_23_gram217_run0_eq

private def box30328_23_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram217_run0 0 0 5 7 (-197838748888387) false).map Grid.toRows)
private def box30328_23_gram217_left : Option (Grid 12) := box30328_23_gram217_leftRows.map Grid.ofRows
private theorem box30328_23_gram217_left_eq : splitChild? row30328Orientation.signs box30328_23_gram217_run0 0 0 5 7 (-197838748888387) false = box30328_23_gram217_left := by decide +kernel

private def box30328_23_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram217_run0 0 0 5 7 (-197838748888387) true).map Grid.toRows)
private def box30328_23_gram217_right : Option (Grid 12) := box30328_23_gram217_rightRows.map Grid.ofRows
private theorem box30328_23_gram217_right_eq : splitChild? row30328Orientation.signs box30328_23_gram217_run0 0 0 5 7 (-197838748888387) true = box30328_23_gram217_right := by decide +kernel

private def box30328_23_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram217_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram218_run0 : Option (Grid 12) := box30328_23_gram218_run0Rows.map Grid.ofRows
private theorem box30328_23_gram218_run0_eq : (box30328_23_gram217_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram218_run0 := by decide +kernel

private theorem box30328_23_gram218_run : box30328_23_gram217_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram218_run0 :=
  box30328_23_gram218_run0_eq

def box30328_23_gram218 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram218_checked : box30328_23_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram217_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram218_run (by decide +kernel)

private def box30328_23_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram217_right.bind (run row30328Orientation.signs 23 0x7063605263b86583865363726532321063b865b086a0317071a531a58073a85387536052a1b053b7a8b5ba756572))).map Grid.toRows)
private def box30328_23_gram219_run0 : Option (Grid 12) := box30328_23_gram219_run0Rows.map Grid.ofRows
private theorem box30328_23_gram219_run0_eq : (box30328_23_gram217_right.bind (run row30328Orientation.signs 23 0x7063605263b86583865363726532321063b865b086a0317071a531a58073a85387536052a1b053b7a8b5ba756572)) = box30328_23_gram219_run0 := by decide +kernel

private theorem box30328_23_gram219_run : box30328_23_gram217_right.bind (run row30328Orientation.signs 23 0x7063605263b86583865363726532321063b865b086a0317071a531a58073a85387536052a1b053b7a8b5ba756572) = box30328_23_gram219_run0 :=
  box30328_23_gram219_run0_eq

def box30328_23_gram219 : Tree 12 := .close 23 0x7063605263b86583865363726532321063b865b086a0317071a531a58073a85387536052a1b053b7a8b5ba756572
private theorem box30328_23_gram219_checked : box30328_23_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram217_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram219_run (by decide +kernel)

def box30328_23_gram217 : Tree 12 := .split 22 0xa37232a0a37265a032a072b5a672a372a072605232a0b370b25072b56572a372a072b052a051b25072502150 5 7 (-197838748888387) box30328_23_gram218 box30328_23_gram219
private theorem box30328_23_gram217_checked : box30328_23_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram216_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram217_run box30328_23_gram217_left_eq box30328_23_gram217_right_eq box30328_23_gram218_checked box30328_23_gram219_checked

private def box30328_23_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram216_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram220_run0 : Option (Grid 12) := box30328_23_gram220_run0Rows.map Grid.ofRows
private theorem box30328_23_gram220_run0_eq : (box30328_23_gram216_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram220_run0 := by decide +kernel

private theorem box30328_23_gram220_run : box30328_23_gram216_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram220_run0 :=
  box30328_23_gram220_run0_eq

def box30328_23_gram220 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram220_checked : box30328_23_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram216_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram220_run (by decide +kernel)

def box30328_23_gram216 : Tree 12 := .split 14 0xb073b370b073b052a1b0b3a0b2a0b073b3a2a372a072327072507230 0 5 (128517674419536) box30328_23_gram217 box30328_23_gram220
private theorem box30328_23_gram216_checked : box30328_23_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram206_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram216_run box30328_23_gram216_left_eq box30328_23_gram216_right_eq box30328_23_gram217_checked box30328_23_gram220_checked

def box30328_23_gram206 : Tree 12 := .split 6 0xb052a05172b5a1b5b2a5ba75 0 7 (105745263104631) box30328_23_gram207 box30328_23_gram216
theorem box30328_23_gram206_checked : box30328_23_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram205_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram206_run box30328_23_gram206_left_eq box30328_23_gram206_right_eq box30328_23_gram207_checked box30328_23_gram216_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
