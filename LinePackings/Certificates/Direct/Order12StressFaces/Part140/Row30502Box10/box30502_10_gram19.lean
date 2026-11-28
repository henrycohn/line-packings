module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.Bounds

/-! # Gram checks for row 30502 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram11_right.bind (run row30502Orientation.signs 4 0x8120819398323120))).map Grid.toRows)
private def box30502_10_gram19_run0 : Option (Grid 12) := box30502_10_gram19_run0Rows.map Grid.ofRows
private theorem box30502_10_gram19_run0_eq : (box30502_10_gram11_right.bind (run row30502Orientation.signs 4 0x8120819398323120)) = box30502_10_gram19_run0 := by decide +kernel

private theorem box30502_10_gram19_run : box30502_10_gram11_right.bind (run row30502Orientation.signs 4 0x8120819398323120) = box30502_10_gram19_run0 :=
  box30502_10_gram19_run0_eq

private def box30502_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram19_run0 0 0 0 5 (188549070389976) false).map Grid.toRows)
private def box30502_10_gram19_left : Option (Grid 12) := box30502_10_gram19_leftRows.map Grid.ofRows
private theorem box30502_10_gram19_left_eq : splitChild? row30502Orientation.signs box30502_10_gram19_run0 0 0 0 5 (188549070389976) false = box30502_10_gram19_left := by decide +kernel

private def box30502_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram19_run0 0 0 0 5 (188549070389976) true).map Grid.toRows)
private def box30502_10_gram19_right : Option (Grid 12) := box30502_10_gram19_rightRows.map Grid.ofRows
private theorem box30502_10_gram19_right_eq : splitChild? row30502Orientation.signs box30502_10_gram19_run0 0 0 0 5 (188549070389976) true = box30502_10_gram19_right := by decide +kernel

private def box30502_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram19_left.bind (run row30502Orientation.signs 20 0xb051b680b160b265b082b051b621b160b265b621b680b082b051b182615281602160615060522150))).map Grid.toRows)
private def box30502_10_gram20_run0 : Option (Grid 12) := box30502_10_gram20_run0Rows.map Grid.ofRows
private theorem box30502_10_gram20_run0_eq : (box30502_10_gram19_left.bind (run row30502Orientation.signs 20 0xb051b680b160b265b082b051b621b160b265b621b680b082b051b182615281602160615060522150)) = box30502_10_gram20_run0 := by decide +kernel

private theorem box30502_10_gram20_run : box30502_10_gram19_left.bind (run row30502Orientation.signs 20 0xb051b680b160b265b082b051b621b160b265b621b680b082b051b182615281602160615060522150) = box30502_10_gram20_run0 :=
  box30502_10_gram20_run0_eq

private def box30502_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram20_run0 0 0 2 3 (102383735640850) false).map Grid.toRows)
private def box30502_10_gram20_left : Option (Grid 12) := box30502_10_gram20_leftRows.map Grid.ofRows
private theorem box30502_10_gram20_left_eq : splitChild? row30502Orientation.signs box30502_10_gram20_run0 0 0 2 3 (102383735640850) false = box30502_10_gram20_left := by decide +kernel

private def box30502_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram20_run0 0 0 2 3 (102383735640850) true).map Grid.toRows)
private def box30502_10_gram20_right : Option (Grid 12) := box30502_10_gram20_rightRows.map Grid.ofRows
private theorem box30502_10_gram20_right_eq : splitChild? row30502Orientation.signs box30502_10_gram20_run0 0 0 2 3 (102383735640850) true = box30502_10_gram20_right := by decide +kernel

private def box30502_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram20_left.bind (run row30502Orientation.signs 32 0xb210218682b3b283b083807381b280b2b38261528732b0327032b0512130b32032b831b587b382b3b283b073b753b153b382b320b386b2657032b051b621b680b160632053203120))).map Grid.toRows)
private def box30502_10_gram21_run0 : Option (Grid 12) := box30502_10_gram21_run0Rows.map Grid.ofRows
private theorem box30502_10_gram21_run0_eq : (box30502_10_gram20_left.bind (run row30502Orientation.signs 32 0xb210218682b3b283b083807381b280b2b38261528732b0327032b0512130b32032b831b587b382b3b283b073b753b153b382b320b386b2657032b051b621b680b160632053203120)) = box30502_10_gram21_run0 := by decide +kernel

private def box30502_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram21_run0.bind (run row30502Orientation.signs 4 0xb210218682b3b283))).map Grid.toRows)
private def box30502_10_gram21_run32 : Option (Grid 12) := box30502_10_gram21_run32Rows.map Grid.ofRows
private theorem box30502_10_gram21_run32_eq : (box30502_10_gram21_run0.bind (run row30502Orientation.signs 4 0xb210218682b3b283)) = box30502_10_gram21_run32 := by decide +kernel

private theorem box30502_10_gram21_run : box30502_10_gram20_left.bind (run row30502Orientation.signs 36 0xb210218682b3b283b083807381b280b2b38261528732b0327032b0512130b32032b831b587b382b3b283b073b753b153b382b320b386b2657032b051b621b680b160632053203120) = box30502_10_gram21_run32 :=
  run_from_eq row30502Orientation.signs 32 4 0xb210218682b3b283b083807381b280b2b38261528732b0327032b0512130b32032b831b587b382b3b283b073b753b153b382b320b386b2657032b051b621b680b160632053203120 box30502_10_gram21_run0_eq (box30502_10_gram21_run32_eq)

def box30502_10_gram21 : Tree 12 := .close 36 0xb210218682b3b283b083807381b280b2b38261528732b0327032b0512130b32032b831b587b382b3b283b073b753b153b382b320b386b2657032b051b621b680b160632053203120
private theorem box30502_10_gram21_checked : box30502_10_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box30502_10_gram21_run (by decide +kernel)

private def box30502_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram20_right.bind (run row30502Orientation.signs 32 0xba97a954a5b3b983b7839753b382a372b93287327532543131608720b3205320a2b9b7a963b832b8b9a7a29731b5b7954395a375a954a5b392b382b3b983b283b382b0825471b05182b0b160b720b620b32074bab283b08254b1b451b05182b0b680b160b720b320b386b265a97480939063b082b061b621b680b16063b8a375809398639063b082905271607620b32063b8a597a3979075b2659753925375327032b051b621b680b160b32063205320))).map Grid.toRows)
private def box30502_10_gram22_run0 : Option (Grid 12) := box30502_10_gram22_run0Rows.map Grid.ofRows
private theorem box30502_10_gram22_run0_eq : (box30502_10_gram20_right.bind (run row30502Orientation.signs 32 0xba97a954a5b3b983b7839753b382a372b93287327532543131608720b3205320a2b9b7a963b832b8b9a7a29731b5b7954395a375a954a5b392b382b3b983b283b382b0825471b05182b0b160b720b620b32074bab283b08254b1b451b05182b0b680b160b720b320b386b265a97480939063b082b061b621b680b16063b8a375809398639063b082905271607620b32063b8a597a3979075b2659753925375327032b051b621b680b160b32063205320)) = box30502_10_gram22_run0 := by decide +kernel

private def box30502_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram22_run0.bind (run row30502Orientation.signs 32 0xba97a954a5b3b983b7839753b382a372b93287327532543131608720b3205320a2b9b7a963b832b8b9a7a29731b5b7954395a375a954a5b392b382b3b983b283b382b0825471b05182b0b160b720b620b32074bab283b08254b1b451b05182b0b680b160b720b320b386b265a9748093))).map Grid.toRows)
private def box30502_10_gram22_run32 : Option (Grid 12) := box30502_10_gram22_run32Rows.map Grid.ofRows
private theorem box30502_10_gram22_run32_eq : (box30502_10_gram22_run0.bind (run row30502Orientation.signs 32 0xba97a954a5b3b983b7839753b382a372b93287327532543131608720b3205320a2b9b7a963b832b8b9a7a29731b5b7954395a375a954a5b392b382b3b983b283b382b0825471b05182b0b160b720b620b32074bab283b08254b1b451b05182b0b680b160b720b320b386b265a9748093)) = box30502_10_gram22_run32 := by decide +kernel

private def box30502_10_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram22_run32.bind (run row30502Orientation.signs 24 0xba97a954a5b3b983b7839753b382a372b93287327532543131608720b3205320a2b9b7a963b832b8b9a7a29731b5b795))).map Grid.toRows)
private def box30502_10_gram22_run64 : Option (Grid 12) := box30502_10_gram22_run64Rows.map Grid.ofRows
private theorem box30502_10_gram22_run64_eq : (box30502_10_gram22_run32.bind (run row30502Orientation.signs 24 0xba97a954a5b3b983b7839753b382a372b93287327532543131608720b3205320a2b9b7a963b832b8b9a7a29731b5b795)) = box30502_10_gram22_run64 := by decide +kernel

private theorem box30502_10_gram22_run : box30502_10_gram20_right.bind (run row30502Orientation.signs 88 0xba97a954a5b3b983b7839753b382a372b93287327532543131608720b3205320a2b9b7a963b832b8b9a7a29731b5b7954395a375a954a5b392b382b3b983b283b382b0825471b05182b0b160b720b620b32074bab283b08254b1b451b05182b0b680b160b720b320b386b265a97480939063b082b061b621b680b16063b8a375809398639063b082905271607620b32063b8a597a3979075b2659753925375327032b051b621b680b160b32063205320) = box30502_10_gram22_run64 :=
  run_from_eq row30502Orientation.signs 32 56 0xba97a954a5b3b983b7839753b382a372b93287327532543131608720b3205320a2b9b7a963b832b8b9a7a29731b5b7954395a375a954a5b392b382b3b983b283b382b0825471b05182b0b160b720b620b32074bab283b08254b1b451b05182b0b680b160b720b320b386b265a97480939063b082b061b621b680b16063b8a375809398639063b082905271607620b32063b8a597a3979075b2659753925375327032b051b621b680b160b32063205320 box30502_10_gram22_run0_eq (run_from_eq row30502Orientation.signs 32 24 0xba97a954a5b3b983b7839753b382a372b93287327532543131608720b3205320a2b9b7a963b832b8b9a7a29731b5b7954395a375a954a5b392b382b3b983b283b382b0825471b05182b0b160b720b620b32074bab283b08254b1b451b05182b0b680b160b720b320b386b265a9748093 box30502_10_gram22_run32_eq (box30502_10_gram22_run64_eq))

def box30502_10_gram22 : Tree 12 := .close 88 0xba97a954a5b3b983b7839753b382a372b93287327532543131608720b3205320a2b9b7a963b832b8b9a7a29731b5b7954395a375a954a5b392b382b3b983b283b382b0825471b05182b0b160b720b620b32074bab283b08254b1b451b05182b0b680b160b720b320b386b265a97480939063b082b061b621b680b16063b8a375809398639063b082905271607620b32063b8a597a3979075b2659753925375327032b051b621b680b160b32063205320
private theorem box30502_10_gram22_checked : box30502_10_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box30502_10_gram22_run (by decide +kernel)

def box30502_10_gram20 : Tree 12 := .split 20 0xb051b680b160b265b082b051b621b160b265b621b680b082b051b182615281602160615060522150 2 3 (102383735640850) box30502_10_gram21 box30502_10_gram22
private theorem box30502_10_gram20_checked : box30502_10_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box30502_10_gram20_run box30502_10_gram20_left_eq box30502_10_gram20_right_eq box30502_10_gram21_checked box30502_10_gram22_checked

private def box30502_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram19_right.bind (run row30502Orientation.signs 9 0xb182b082b05181b2b1828160216060522150))).map Grid.toRows)
private def box30502_10_gram23_run0 : Option (Grid 12) := box30502_10_gram23_run0Rows.map Grid.ofRows
private theorem box30502_10_gram23_run0_eq : (box30502_10_gram19_right.bind (run row30502Orientation.signs 9 0xb182b082b05181b2b1828160216060522150)) = box30502_10_gram23_run0 := by decide +kernel

private theorem box30502_10_gram23_run : box30502_10_gram19_right.bind (run row30502Orientation.signs 9 0xb182b082b05181b2b1828160216060522150) = box30502_10_gram23_run0 :=
  box30502_10_gram23_run0_eq

private def box30502_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram23_run0 0 0 2 3 (102383735640850) false).map Grid.toRows)
private def box30502_10_gram23_left : Option (Grid 12) := box30502_10_gram23_leftRows.map Grid.ofRows
private theorem box30502_10_gram23_left_eq : splitChild? row30502Orientation.signs box30502_10_gram23_run0 0 0 2 3 (102383735640850) false = box30502_10_gram23_left := by decide +kernel

private def box30502_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram23_run0 0 0 2 3 (102383735640850) true).map Grid.toRows)
private def box30502_10_gram23_right : Option (Grid 12) := box30502_10_gram23_rightRows.map Grid.ofRows
private theorem box30502_10_gram23_right_eq : splitChild? row30502Orientation.signs box30502_10_gram23_run0 0 0 2 3 (102383735640850) true = box30502_10_gram23_right := by decide +kernel

private def box30502_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram23_left.bind (run row30502Orientation.signs 32 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3a5b38073b382b732b03254b18761b061b451b621b680b160b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b1607160b32061b5b265807381b2b382b182b0828761b061b621b680816071606175b2658073b15381b2b38287328761b68071607620a597b386975375327032b051b621b680632053203120))).map Grid.toRows)
private def box30502_10_gram24_run0 : Option (Grid 12) := box30502_10_gram24_run0Rows.map Grid.ofRows
private theorem box30502_10_gram24_run0_eq : (box30502_10_gram23_left.bind (run row30502Orientation.signs 32 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3a5b38073b382b732b03254b18761b061b451b621b680b160b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b1607160b32061b5b265807381b2b382b182b0828761b061b621b680816071606175b2658073b15381b2b38287328761b68071607620a597b386975375327032b051b621b680632053203120)) = box30502_10_gram24_run0 := by decide +kernel

private def box30502_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram24_run0.bind (run row30502Orientation.signs 32 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3a5b38073b382b732b03254b18761b061b451b621b680b160b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b1607160b32061b5b2658073))).map Grid.toRows)
private def box30502_10_gram24_run32 : Option (Grid 12) := box30502_10_gram24_run32Rows.map Grid.ofRows
private theorem box30502_10_gram24_run32_eq : (box30502_10_gram24_run0.bind (run row30502Orientation.signs 32 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3a5b38073b382b732b03254b18761b061b451b621b680b160b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b1607160b32061b5b2658073)) = box30502_10_gram24_run32 := by decide +kernel

private def box30502_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram24_run32.bind (run row30502Orientation.signs 32 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3))).map Grid.toRows)
private def box30502_10_gram24_run64 : Option (Grid 12) := box30502_10_gram24_run64Rows.map Grid.ofRows
private theorem box30502_10_gram24_run64_eq : (box30502_10_gram24_run32.bind (run row30502Orientation.signs 32 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3)) = box30502_10_gram24_run64 := by decide +kernel

private def box30502_10_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram24_run64.bind (run row30502Orientation.signs 28 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620))).map Grid.toRows)
private def box30502_10_gram24_run96 : Option (Grid 12) := box30502_10_gram24_run96Rows.map Grid.ofRows
private theorem box30502_10_gram24_run96_eq : (box30502_10_gram24_run64.bind (run row30502Orientation.signs 28 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620)) = box30502_10_gram24_run96 := by decide +kernel

private theorem box30502_10_gram24_run : box30502_10_gram23_left.bind (run row30502Orientation.signs 124 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3a5b38073b382b732b03254b18761b061b451b621b680b160b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b1607160b32061b5b265807381b2b382b182b0828761b061b621b680816071606175b2658073b15381b2b38287328761b68071607620a597b386975375327032b051b621b680632053203120) = box30502_10_gram24_run96 :=
  run_from_eq row30502Orientation.signs 32 92 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3a5b38073b382b732b03254b18761b061b451b621b680b160b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b1607160b32061b5b265807381b2b382b182b0828761b061b621b680816071606175b2658073b15381b2b38287328761b68071607620a597b386975375327032b051b621b680632053203120 box30502_10_gram24_run0_eq (run_from_eq row30502Orientation.signs 32 60 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3a5b38073b382b732b03254b18761b061b451b621b680b160b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b1607160b32061b5b2658073 box30502_10_gram24_run32_eq (run_from_eq row30502Orientation.signs 32 28 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3 box30502_10_gram24_run64_eq (box30502_10_gram24_run96_eq)))

def box30502_10_gram24 : Tree 12 := .close 124 0x9073906390b2974171607620632074ba63b8b49792b6918661b574a574959174a5b3b98360b2b3825471b06182b0b680b1607160b720b620b320b7a9b9a761b574a5a3759175b265a954a5b3b9838073986381b2b3828732b0325471b06182b0b680b1607160b720b620b32074ba61b5a375b265a97487b3a5b38073b382b732b03254b18761b061b451b621b680b160b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b1607160b32061b5b265807381b2b382b182b0828761b061b621b680816071606175b2658073b15381b2b38287328761b68071607620a597b386975375327032b051b621b680632053203120
private theorem box30502_10_gram24_checked : box30502_10_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box30502_10_gram24_run (by decide +kernel)

private def box30502_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram23_right.bind (run row30502Orientation.signs 32 0x61b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b62161b5b26581b2b182b680816061b5b26580738761b621b680716076207032b051))).map Grid.toRows)
private def box30502_10_gram25_run0 : Option (Grid 12) := box30502_10_gram25_run0Rows.map Grid.ofRows
private theorem box30502_10_gram25_run0_eq : (box30502_10_gram23_right.bind (run row30502Orientation.signs 32 0x61b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b62161b5b26581b2b182b680816061b5b26580738761b621b680716076207032b051)) = box30502_10_gram25_run0 := by decide +kernel

private def box30502_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram25_run0.bind (run row30502Orientation.signs 24 0x61b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b2658073))).map Grid.toRows)
private def box30502_10_gram25_run32 : Option (Grid 12) := box30502_10_gram25_run32Rows.map Grid.ofRows
private theorem box30502_10_gram25_run32_eq : (box30502_10_gram25_run0.bind (run row30502Orientation.signs 24 0x61b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b2658073)) = box30502_10_gram25_run32 := by decide +kernel

private theorem box30502_10_gram25_run : box30502_10_gram23_right.bind (run row30502Orientation.signs 56 0x61b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b62161b5b26581b2b182b680816061b5b26580738761b621b680716076207032b051) = box30502_10_gram25_run32 :=
  run_from_eq row30502Orientation.signs 32 24 0x61b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b62161b5b26581b2b182b680816061b5b26580738761b621b680716076207032b051 box30502_10_gram25_run0_eq (box30502_10_gram25_run32_eq)

private def box30502_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram25_run32 0 0 0 5 (198200374252375) false).map Grid.toRows)
private def box30502_10_gram25_left : Option (Grid 12) := box30502_10_gram25_leftRows.map Grid.ofRows
private theorem box30502_10_gram25_left_eq : splitChild? row30502Orientation.signs box30502_10_gram25_run32 0 0 0 5 (198200374252375) false = box30502_10_gram25_left := by decide +kernel

private def box30502_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram25_run32 0 0 0 5 (198200374252375) true).map Grid.toRows)
private def box30502_10_gram25_right : Option (Grid 12) := box30502_10_gram25_rightRows.map Grid.ofRows
private theorem box30502_10_gram25_right_eq : splitChild? row30502Orientation.signs box30502_10_gram25_run32 0 0 0 5 (198200374252375) true = box30502_10_gram25_right := by decide +kernel

private def box30502_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram25_left.bind (run row30502Orientation.signs 23 0x807380b2873282b1b2818261b061b6806180b16081602160b086807381b26052873287618261b051b62161502150))).map Grid.toRows)
private def box30502_10_gram26_run0 : Option (Grid 12) := box30502_10_gram26_run0Rows.map Grid.ofRows
private theorem box30502_10_gram26_run0_eq : (box30502_10_gram25_left.bind (run row30502Orientation.signs 23 0x807380b2873282b1b2818261b061b6806180b16081602160b086807381b26052873287618261b051b62161502150)) = box30502_10_gram26_run0 := by decide +kernel

private theorem box30502_10_gram26_run : box30502_10_gram25_left.bind (run row30502Orientation.signs 23 0x807380b2873282b1b2818261b061b6806180b16081602160b086807381b26052873287618261b051b62161502150) = box30502_10_gram26_run0 :=
  box30502_10_gram26_run0_eq

def box30502_10_gram26 : Tree 12 := .close 23 0x807380b2873282b1b2818261b061b6806180b16081602160b086807381b26052873287618261b051b62161502150
private theorem box30502_10_gram26_checked : box30502_10_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box30502_10_gram26_run (by decide +kernel)

private def box30502_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram25_right.bind (run row30502Orientation.signs 28 0x6083807380b2873282b1b2818261b061b6806180b16081602160632063b8b086807381b2b182605287328261b051b621b68081602150b320))).map Grid.toRows)
private def box30502_10_gram27_run0 : Option (Grid 12) := box30502_10_gram27_run0Rows.map Grid.ofRows
private theorem box30502_10_gram27_run0_eq : (box30502_10_gram25_right.bind (run row30502Orientation.signs 28 0x6083807380b2873282b1b2818261b061b6806180b16081602160632063b8b086807381b2b182605287328261b051b621b68081602150b320)) = box30502_10_gram27_run0 := by decide +kernel

private theorem box30502_10_gram27_run : box30502_10_gram25_right.bind (run row30502Orientation.signs 28 0x6083807380b2873282b1b2818261b061b6806180b16081602160632063b8b086807381b2b182605287328261b051b621b68081602150b320) = box30502_10_gram27_run0 :=
  box30502_10_gram27_run0_eq

def box30502_10_gram27 : Tree 12 := .close 28 0x6083807380b2873282b1b2818261b061b6806180b16081602160632063b8b086807381b2b182605287328261b051b621b68081602150b320
private theorem box30502_10_gram27_checked : box30502_10_gram27.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box30502_10_gram27_run (by decide +kernel)

def box30502_10_gram25 : Tree 12 := .split 56 0x61b5b265807381b2b1828761b051b621b680816061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b6808160716061b5b265807381b2b1828761b051b62161b5b26581b2b182b680816061b5b26580738761b621b680716076207032b051 0 5 (198200374252375) box30502_10_gram26 box30502_10_gram27
private theorem box30502_10_gram25_checked : box30502_10_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box30502_10_gram25_run box30502_10_gram25_left_eq box30502_10_gram25_right_eq box30502_10_gram26_checked box30502_10_gram27_checked

def box30502_10_gram23 : Tree 12 := .split 9 0xb182b082b05181b2b1828160216060522150 2 3 (102383735640850) box30502_10_gram24 box30502_10_gram25
private theorem box30502_10_gram23_checked : box30502_10_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box30502_10_gram23_run box30502_10_gram23_left_eq box30502_10_gram23_right_eq box30502_10_gram24_checked box30502_10_gram25_checked

def box30502_10_gram19 : Tree 12 := .split 4 0x8120819398323120 0 5 (188549070389976) box30502_10_gram20 box30502_10_gram23
theorem box30502_10_gram19_checked : box30502_10_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box30502_10_gram19_run box30502_10_gram19_left_eq box30502_10_gram19_right_eq box30502_10_gram20_checked box30502_10_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
