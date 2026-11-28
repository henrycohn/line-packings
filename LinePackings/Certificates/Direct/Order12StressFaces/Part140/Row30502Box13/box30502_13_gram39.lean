module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

/-! # Gram checks for row 30502 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram25_right.bind (run row30502Orientation.signs 8 0xb082b051b18281608120819398323120))).map Grid.toRows)
private def box30502_13_gram39_run0 : Option (Grid 12) := box30502_13_gram39_run0Rows.map Grid.ofRows
private theorem box30502_13_gram39_run0_eq : (box30502_13_gram25_right.bind (run row30502Orientation.signs 8 0xb082b051b18281608120819398323120)) = box30502_13_gram39_run0 := by decide +kernel

private theorem box30502_13_gram39_run : box30502_13_gram25_right.bind (run row30502Orientation.signs 8 0xb082b051b18281608120819398323120) = box30502_13_gram39_run0 :=
  box30502_13_gram39_run0_eq

private def box30502_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram39_run0 0 0 0 5 (189860125100616) false).map Grid.toRows)
private def box30502_13_gram39_left : Option (Grid 12) := box30502_13_gram39_leftRows.map Grid.ofRows
private theorem box30502_13_gram39_left_eq : splitChild? row30502Orientation.signs box30502_13_gram39_run0 0 0 0 5 (189860125100616) false = box30502_13_gram39_left := by decide +kernel

private def box30502_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram39_run0 0 0 0 5 (189860125100616) true).map Grid.toRows)
private def box30502_13_gram39_right : Option (Grid 12) := box30502_13_gram39_rightRows.map Grid.ofRows
private theorem box30502_13_gram39_right_eq : splitChild? row30502Orientation.signs box30502_13_gram39_run0 0 0 0 5 (189860125100616) true = box30502_13_gram39_right := by decide +kernel

private def box30502_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram39_left.bind (run row30502Orientation.signs 8 0xb680b051b1828160216081b260522150))).map Grid.toRows)
private def box30502_13_gram40_run0 : Option (Grid 12) := box30502_13_gram40_run0Rows.map Grid.ofRows
private theorem box30502_13_gram40_run0_eq : (box30502_13_gram39_left.bind (run row30502Orientation.signs 8 0xb680b051b1828160216081b260522150)) = box30502_13_gram40_run0 := by decide +kernel

private theorem box30502_13_gram40_run : box30502_13_gram39_left.bind (run row30502Orientation.signs 8 0xb680b051b1828160216081b260522150) = box30502_13_gram40_run0 :=
  box30502_13_gram40_run0_eq

private def box30502_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram40_run0 0 0 2 3 (103042240583208) false).map Grid.toRows)
private def box30502_13_gram40_left : Option (Grid 12) := box30502_13_gram40_leftRows.map Grid.ofRows
private theorem box30502_13_gram40_left_eq : splitChild? row30502Orientation.signs box30502_13_gram40_run0 0 0 2 3 (103042240583208) false = box30502_13_gram40_left := by decide +kernel

private def box30502_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram40_run0 0 0 2 3 (103042240583208) true).map Grid.toRows)
private def box30502_13_gram40_right : Option (Grid 12) := box30502_13_gram40_rightRows.map Grid.ofRows
private theorem box30502_13_gram40_right_eq : splitChild? row30502Orientation.signs box30502_13_gram40_run0 0 0 2 3 (103042240583208) true = box30502_13_gram40_right := by decide +kernel

private def box30502_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram40_left.bind (run row30502Orientation.signs 14 0xb320b051b621b1828160437561757620712054977532703253203120))).map Grid.toRows)
private def box30502_13_gram41_run0 : Option (Grid 12) := box30502_13_gram41_run0Rows.map Grid.ofRows
private theorem box30502_13_gram41_run0_eq : (box30502_13_gram40_left.bind (run row30502Orientation.signs 14 0xb320b051b621b1828160437561757620712054977532703253203120)) = box30502_13_gram41_run0 := by decide +kernel

private theorem box30502_13_gram41_run : box30502_13_gram40_left.bind (run row30502Orientation.signs 14 0xb320b051b621b1828160437561757620712054977532703253203120) = box30502_13_gram41_run0 :=
  box30502_13_gram41_run0_eq

private def box30502_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram41_run0 0 0 0 5 (180310194733137) false).map Grid.toRows)
private def box30502_13_gram41_left : Option (Grid 12) := box30502_13_gram41_leftRows.map Grid.ofRows
private theorem box30502_13_gram41_left_eq : splitChild? row30502Orientation.signs box30502_13_gram41_run0 0 0 0 5 (180310194733137) false = box30502_13_gram41_left := by decide +kernel

private def box30502_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram41_run0 0 0 0 5 (180310194733137) true).map Grid.toRows)
private def box30502_13_gram41_right : Option (Grid 12) := box30502_13_gram41_rightRows.map Grid.ofRows
private theorem box30502_13_gram41_right_eq : splitChild? row30502Orientation.signs box30502_13_gram41_run0 0 0 0 5 (180310194733137) true = box30502_13_gram41_right := by decide +kernel

private def box30502_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram41_left.bind (run row30502Orientation.signs 32 0xb630b61063b8b0836083807380b2b3828732b032b261b0618731b62182b0b6803160b32063b8b086b265b6838073b15381b2b382b18287328761b051b621b16081607160216061507620b32063203120b386b26581b263526052b051b62121505320))).map Grid.toRows)
private def box30502_13_gram42_run0 : Option (Grid 12) := box30502_13_gram42_run0Rows.map Grid.ofRows
private theorem box30502_13_gram42_run0_eq : (box30502_13_gram41_left.bind (run row30502Orientation.signs 32 0xb630b61063b8b0836083807380b2b3828732b032b261b0618731b62182b0b6803160b32063b8b086b265b6838073b15381b2b382b18287328761b051b621b16081607160216061507620b32063203120b386b26581b263526052b051b62121505320)) = box30502_13_gram42_run0 := by decide +kernel

private def box30502_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram42_run0.bind (run row30502Orientation.signs 17 0xb630b61063b8b0836083807380b2b3828732b032b261b0618731b62182b0b6803160))).map Grid.toRows)
private def box30502_13_gram42_run32 : Option (Grid 12) := box30502_13_gram42_run32Rows.map Grid.ofRows
private theorem box30502_13_gram42_run32_eq : (box30502_13_gram42_run0.bind (run row30502Orientation.signs 17 0xb630b61063b8b0836083807380b2b3828732b032b261b0618731b62182b0b6803160)) = box30502_13_gram42_run32 := by decide +kernel

private theorem box30502_13_gram42_run : box30502_13_gram41_left.bind (run row30502Orientation.signs 49 0xb630b61063b8b0836083807380b2b3828732b032b261b0618731b62182b0b6803160b32063b8b086b265b6838073b15381b2b382b18287328761b051b621b16081607160216061507620b32063203120b386b26581b263526052b051b62121505320) = box30502_13_gram42_run32 :=
  run_from_eq row30502Orientation.signs 32 17 0xb630b61063b8b0836083807380b2b3828732b032b261b0618731b62182b0b6803160b32063b8b086b265b6838073b15381b2b382b18287328761b051b621b16081607160216061507620b32063203120b386b26581b263526052b051b62121505320 box30502_13_gram42_run0_eq (box30502_13_gram42_run32_eq)

def box30502_13_gram42 : Tree 12 := .close 49 0xb630b61063b8b0836083807380b2b3828732b032b261b0618731b62182b0b6803160b32063b8b086b265b6838073b15381b2b382b18287328761b051b621b16081607160216061507620b32063203120b386b26581b263526052b051b62121505320
private theorem box30502_13_gram42_checked : box30502_13_gram42.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram42_run (by decide +kernel)

private def box30502_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram41_right.bind (run row30502Orientation.signs 32 0x719497839863873263818261873182b08160316074ba63b89186b2658073b45381b2b382b1628732b0325471b7618261b0618731b62182b0b68081603160b32074ba63b8b0864395b265b6838073b753b453b15381b2b382b18287328761b0515431b621b16081607160216061507620b3206320312063b84395b365b265b06581b2b182635260527532b0515431b621b160615021505320))).map Grid.toRows)
private def box30502_13_gram43_run0 : Option (Grid 12) := box30502_13_gram43_run0Rows.map Grid.ofRows
private theorem box30502_13_gram43_run0_eq : (box30502_13_gram41_right.bind (run row30502Orientation.signs 32 0x719497839863873263818261873182b08160316074ba63b89186b2658073b45381b2b382b1628732b0325471b7618261b0618731b62182b0b68081603160b32074ba63b8b0864395b265b6838073b753b453b15381b2b382b18287328761b0515431b621b16081607160216061507620b3206320312063b84395b365b265b06581b2b182635260527532b0515431b621b160615021505320)) = box30502_13_gram43_run0 := by decide +kernel

private def box30502_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram43_run0.bind (run row30502Orientation.signs 32 0x719497839863873263818261873182b08160316074ba63b89186b2658073b45381b2b382b1628732b0325471b7618261b0618731b62182b0b68081603160b32074ba63b8b0864395b265b6838073b753b453b15381b2b382))).map Grid.toRows)
private def box30502_13_gram43_run32 : Option (Grid 12) := box30502_13_gram43_run32Rows.map Grid.ofRows
private theorem box30502_13_gram43_run32_eq : (box30502_13_gram43_run0.bind (run row30502Orientation.signs 32 0x719497839863873263818261873182b08160316074ba63b89186b2658073b45381b2b382b1628732b0325471b7618261b0618731b62182b0b68081603160b32074ba63b8b0864395b265b6838073b753b453b15381b2b382)) = box30502_13_gram43_run32 := by decide +kernel

private def box30502_13_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram43_run32.bind (run row30502Orientation.signs 12 0x719497839863873263818261873182b08160316074ba63b8))).map Grid.toRows)
private def box30502_13_gram43_run64 : Option (Grid 12) := box30502_13_gram43_run64Rows.map Grid.ofRows
private theorem box30502_13_gram43_run64_eq : (box30502_13_gram43_run32.bind (run row30502Orientation.signs 12 0x719497839863873263818261873182b08160316074ba63b8)) = box30502_13_gram43_run64 := by decide +kernel

private theorem box30502_13_gram43_run : box30502_13_gram41_right.bind (run row30502Orientation.signs 76 0x719497839863873263818261873182b08160316074ba63b89186b2658073b45381b2b382b1628732b0325471b7618261b0618731b62182b0b68081603160b32074ba63b8b0864395b265b6838073b753b453b15381b2b382b18287328761b0515431b621b16081607160216061507620b3206320312063b84395b365b265b06581b2b182635260527532b0515431b621b160615021505320) = box30502_13_gram43_run64 :=
  run_from_eq row30502Orientation.signs 32 44 0x719497839863873263818261873182b08160316074ba63b89186b2658073b45381b2b382b1628732b0325471b7618261b0618731b62182b0b68081603160b32074ba63b8b0864395b265b6838073b753b453b15381b2b382b18287328761b0515431b621b16081607160216061507620b3206320312063b84395b365b265b06581b2b182635260527532b0515431b621b160615021505320 box30502_13_gram43_run0_eq (run_from_eq row30502Orientation.signs 32 12 0x719497839863873263818261873182b08160316074ba63b89186b2658073b45381b2b382b1628732b0325471b7618261b0618731b62182b0b68081603160b32074ba63b8b0864395b265b6838073b753b453b15381b2b382 box30502_13_gram43_run32_eq (box30502_13_gram43_run64_eq))

def box30502_13_gram43 : Tree 12 := .close 76 0x719497839863873263818261873182b08160316074ba63b89186b2658073b45381b2b382b1628732b0325471b7618261b0618731b62182b0b68081603160b32074ba63b8b0864395b265b6838073b753b453b15381b2b382b18287328761b0515431b621b16081607160216061507620b3206320312063b84395b365b265b06581b2b182635260527532b0515431b621b160615021505320
private theorem box30502_13_gram43_checked : box30502_13_gram43.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram43_run (by decide +kernel)

def box30502_13_gram41 : Tree 12 := .split 14 0xb320b051b621b1828160437561757620712054977532703253203120 0 5 (180310194733137) box30502_13_gram42 box30502_13_gram43
private theorem box30502_13_gram41_checked : box30502_13_gram41.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram41_run box30502_13_gram41_left_eq box30502_13_gram41_right_eq box30502_13_gram42_checked box30502_13_gram43_checked

private def box30502_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram40_right.bind (run row30502Orientation.signs 19 0x4395543143955431439554314395543143955431a59754974375975375327032b32053203120))).map Grid.toRows)
private def box30502_13_gram44_run0 : Option (Grid 12) := box30502_13_gram44_run0Rows.map Grid.ofRows
private theorem box30502_13_gram44_run0_eq : (box30502_13_gram40_right.bind (run row30502Orientation.signs 19 0x4395543143955431439554314395543143955431a59754974375975375327032b32053203120)) = box30502_13_gram44_run0 := by decide +kernel

private theorem box30502_13_gram44_run : box30502_13_gram40_right.bind (run row30502Orientation.signs 19 0x4395543143955431439554314395543143955431a59754974375975375327032b32053203120) = box30502_13_gram44_run0 :=
  box30502_13_gram44_run0_eq

private def box30502_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram44_run0 0 0 0 5 (180310194733137) false).map Grid.toRows)
private def box30502_13_gram44_left : Option (Grid 12) := box30502_13_gram44_leftRows.map Grid.ofRows
private theorem box30502_13_gram44_left_eq : splitChild? row30502Orientation.signs box30502_13_gram44_run0 0 0 0 5 (180310194733137) false = box30502_13_gram44_left := by decide +kernel

private def box30502_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram44_run0 0 0 0 5 (180310194733137) true).map Grid.toRows)
private def box30502_13_gram44_right : Option (Grid 12) := box30502_13_gram44_rightRows.map Grid.ofRows
private theorem box30502_13_gram44_right_eq : splitChild? row30502Orientation.signs box30502_13_gram44_run0 0 0 0 5 (180310194733137) true = box30502_13_gram44_right := by decide +kernel

private def box30502_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram44_left.bind (run row30502Orientation.signs 32 0x705275b9b7a9b9a7a954a5b3b983b753b382543182603160b32063b8b3864395b265809398639052b0515431b621b680b32063203120a3974395a375b26597539253b1826052b051b621b16081606150215075205320))).map Grid.toRows)
private def box30502_13_gram45_run0 : Option (Grid 12) := box30502_13_gram45_run0Rows.map Grid.ofRows
private theorem box30502_13_gram45_run0_eq : (box30502_13_gram44_left.bind (run row30502Orientation.signs 32 0x705275b9b7a9b9a7a954a5b3b983b753b382543182603160b32063b8b3864395b265809398639052b0515431b621b680b32063203120a3974395a375b26597539253b1826052b051b621b16081606150215075205320)) = box30502_13_gram45_run0 := by decide +kernel

private def box30502_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram45_run0.bind (run row30502Orientation.signs 11 0x705275b9b7a9b9a7a954a5b3b983b753b38254318260))).map Grid.toRows)
private def box30502_13_gram45_run32 : Option (Grid 12) := box30502_13_gram45_run32Rows.map Grid.ofRows
private theorem box30502_13_gram45_run32_eq : (box30502_13_gram45_run0.bind (run row30502Orientation.signs 11 0x705275b9b7a9b9a7a954a5b3b983b753b38254318260)) = box30502_13_gram45_run32 := by decide +kernel

private theorem box30502_13_gram45_run : box30502_13_gram44_left.bind (run row30502Orientation.signs 43 0x705275b9b7a9b9a7a954a5b3b983b753b382543182603160b32063b8b3864395b265809398639052b0515431b621b680b32063203120a3974395a375b26597539253b1826052b051b621b16081606150215075205320) = box30502_13_gram45_run32 :=
  run_from_eq row30502Orientation.signs 32 11 0x705275b9b7a9b9a7a954a5b3b983b753b382543182603160b32063b8b3864395b265809398639052b0515431b621b680b32063203120a3974395a375b26597539253b1826052b051b621b16081606150215075205320 box30502_13_gram45_run0_eq (box30502_13_gram45_run32_eq)

def box30502_13_gram45 : Tree 12 := .close 43 0x705275b9b7a9b9a7a954a5b3b983b753b382543182603160b32063b8b3864395b265809398639052b0515431b621b680b32063203120a3974395a375b26597539253b1826052b051b621b16081606150215075205320
private theorem box30502_13_gram45_checked : box30502_13_gram45.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram45_run (by decide +kernel)

private def box30502_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram44_right.bind (run row30502Orientation.signs 32 0x762176b0b68071b9b7a9b9a791869174a954a5b3b9838073745381b2b382b062b7328732547187618261b0518731b68081603160b32074ba63b8a597a375b765b265a954a354a5b3b6838073b4537453b15381b2b382b1828761b0515431b621b16081607160216061507620b3206320312063b8a397b3864395a375b265b065975381b2635260527532b0515431b621b160615021505320))).map Grid.toRows)
private def box30502_13_gram46_run0 : Option (Grid 12) := box30502_13_gram46_run0Rows.map Grid.ofRows
private theorem box30502_13_gram46_run0_eq : (box30502_13_gram44_right.bind (run row30502Orientation.signs 32 0x762176b0b68071b9b7a9b9a791869174a954a5b3b9838073745381b2b382b062b7328732547187618261b0518731b68081603160b32074ba63b8a597a375b765b265a954a354a5b3b6838073b4537453b15381b2b382b1828761b0515431b621b16081607160216061507620b3206320312063b8a397b3864395a375b265b065975381b2635260527532b0515431b621b160615021505320)) = box30502_13_gram46_run0 := by decide +kernel

private def box30502_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram46_run0.bind (run row30502Orientation.signs 32 0x762176b0b68071b9b7a9b9a791869174a954a5b3b9838073745381b2b382b062b7328732547187618261b0518731b68081603160b32074ba63b8a597a375b765b265a954a354a5b3b6838073b4537453b15381b2b382b182))).map Grid.toRows)
private def box30502_13_gram46_run32 : Option (Grid 12) := box30502_13_gram46_run32Rows.map Grid.ofRows
private theorem box30502_13_gram46_run32_eq : (box30502_13_gram46_run0.bind (run row30502Orientation.signs 32 0x762176b0b68071b9b7a9b9a791869174a954a5b3b9838073745381b2b382b062b7328732547187618261b0518731b68081603160b32074ba63b8a597a375b765b265a954a354a5b3b6838073b4537453b15381b2b382b182)) = box30502_13_gram46_run32 := by decide +kernel

private def box30502_13_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram46_run32.bind (run row30502Orientation.signs 12 0x762176b0b68071b9b7a9b9a791869174a954a5b3b9838073))).map Grid.toRows)
private def box30502_13_gram46_run64 : Option (Grid 12) := box30502_13_gram46_run64Rows.map Grid.ofRows
private theorem box30502_13_gram46_run64_eq : (box30502_13_gram46_run32.bind (run row30502Orientation.signs 12 0x762176b0b68071b9b7a9b9a791869174a954a5b3b9838073)) = box30502_13_gram46_run64 := by decide +kernel

private theorem box30502_13_gram46_run : box30502_13_gram44_right.bind (run row30502Orientation.signs 76 0x762176b0b68071b9b7a9b9a791869174a954a5b3b9838073745381b2b382b062b7328732547187618261b0518731b68081603160b32074ba63b8a597a375b765b265a954a354a5b3b6838073b4537453b15381b2b382b1828761b0515431b621b16081607160216061507620b3206320312063b8a397b3864395a375b265b065975381b2635260527532b0515431b621b160615021505320) = box30502_13_gram46_run64 :=
  run_from_eq row30502Orientation.signs 32 44 0x762176b0b68071b9b7a9b9a791869174a954a5b3b9838073745381b2b382b062b7328732547187618261b0518731b68081603160b32074ba63b8a597a375b765b265a954a354a5b3b6838073b4537453b15381b2b382b1828761b0515431b621b16081607160216061507620b3206320312063b8a397b3864395a375b265b065975381b2635260527532b0515431b621b160615021505320 box30502_13_gram46_run0_eq (run_from_eq row30502Orientation.signs 32 12 0x762176b0b68071b9b7a9b9a791869174a954a5b3b9838073745381b2b382b062b7328732547187618261b0518731b68081603160b32074ba63b8a597a375b765b265a954a354a5b3b6838073b4537453b15381b2b382b182 box30502_13_gram46_run32_eq (box30502_13_gram46_run64_eq))

def box30502_13_gram46 : Tree 12 := .close 76 0x762176b0b68071b9b7a9b9a791869174a954a5b3b9838073745381b2b382b062b7328732547187618261b0518731b68081603160b32074ba63b8a597a375b765b265a954a354a5b3b6838073b4537453b15381b2b382b1828761b0515431b621b16081607160216061507620b3206320312063b8a397b3864395a375b265b065975381b2635260527532b0515431b621b160615021505320
private theorem box30502_13_gram46_checked : box30502_13_gram46.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram46_run (by decide +kernel)

def box30502_13_gram44 : Tree 12 := .split 19 0x4395543143955431439554314395543143955431a59754974375975375327032b32053203120 0 5 (180310194733137) box30502_13_gram45 box30502_13_gram46
private theorem box30502_13_gram44_checked : box30502_13_gram44.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram44_run box30502_13_gram44_left_eq box30502_13_gram44_right_eq box30502_13_gram45_checked box30502_13_gram46_checked

def box30502_13_gram40 : Tree 12 := .split 8 0xb680b051b1828160216081b260522150 2 3 (103042240583208) box30502_13_gram41 box30502_13_gram44
private theorem box30502_13_gram40_checked : box30502_13_gram40.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram40_run box30502_13_gram40_left_eq box30502_13_gram40_right_eq box30502_13_gram41_checked box30502_13_gram44_checked

private def box30502_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram39_right.bind (run row30502Orientation.signs 4 0x216081b260522150))).map Grid.toRows)
private def box30502_13_gram47_run0 : Option (Grid 12) := box30502_13_gram47_run0Rows.map Grid.ofRows
private theorem box30502_13_gram47_run0_eq : (box30502_13_gram39_right.bind (run row30502Orientation.signs 4 0x216081b260522150)) = box30502_13_gram47_run0 := by decide +kernel

private theorem box30502_13_gram47_run : box30502_13_gram39_right.bind (run row30502Orientation.signs 4 0x216081b260522150) = box30502_13_gram47_run0 :=
  box30502_13_gram47_run0_eq

private def box30502_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram47_run0 0 0 2 3 (103042240583208) false).map Grid.toRows)
private def box30502_13_gram47_left : Option (Grid 12) := box30502_13_gram47_leftRows.map Grid.ofRows
private theorem box30502_13_gram47_left_eq : splitChild? row30502Orientation.signs box30502_13_gram47_run0 0 0 2 3 (103042240583208) false = box30502_13_gram47_left := by decide +kernel

private def box30502_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram47_run0 0 0 2 3 (103042240583208) true).map Grid.toRows)
private def box30502_13_gram47_right : Option (Grid 12) := box30502_13_gram47_rightRows.map Grid.ofRows
private theorem box30502_13_gram47_right_eq : splitChild? row30502Orientation.signs box30502_13_gram47_run0 0 0 2 3 (103042240583208) true = box30502_13_gram47_right := by decide +kernel

private def box30502_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram47_left.bind (run row30502Orientation.signs 32 0x807381b2b182b0828761b0518160b265807381b28761b621b680b182b0518160807381b2b1828732876181607160a3954395437561758073876171607620a597549797538732753270325320))).map Grid.toRows)
private def box30502_13_gram48_run0 : Option (Grid 12) := box30502_13_gram48_run0Rows.map Grid.ofRows
private theorem box30502_13_gram48_run0_eq : (box30502_13_gram47_left.bind (run row30502Orientation.signs 32 0x807381b2b182b0828761b0518160b265807381b28761b621b680b182b0518160807381b2b1828732876181607160a3954395437561758073876171607620a597549797538732753270325320)) = box30502_13_gram48_run0 := by decide +kernel

private def box30502_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram48_run0.bind (run row30502Orientation.signs 6 0x807381b2b182b0828761b051))).map Grid.toRows)
private def box30502_13_gram48_run32 : Option (Grid 12) := box30502_13_gram48_run32Rows.map Grid.ofRows
private theorem box30502_13_gram48_run32_eq : (box30502_13_gram48_run0.bind (run row30502Orientation.signs 6 0x807381b2b182b0828761b051)) = box30502_13_gram48_run32 := by decide +kernel

private theorem box30502_13_gram48_run : box30502_13_gram47_left.bind (run row30502Orientation.signs 38 0x807381b2b182b0828761b0518160b265807381b28761b621b680b182b0518160807381b2b1828732876181607160a3954395437561758073876171607620a597549797538732753270325320) = box30502_13_gram48_run32 :=
  run_from_eq row30502Orientation.signs 32 6 0x807381b2b182b0828761b0518160b265807381b28761b621b680b182b0518160807381b2b1828732876181607160a3954395437561758073876171607620a597549797538732753270325320 box30502_13_gram48_run0_eq (box30502_13_gram48_run32_eq)

private def box30502_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram48_run32 0 0 0 5 (199410055468094) false).map Grid.toRows)
private def box30502_13_gram48_left : Option (Grid 12) := box30502_13_gram48_leftRows.map Grid.ofRows
private theorem box30502_13_gram48_left_eq : splitChild? row30502Orientation.signs box30502_13_gram48_run32 0 0 0 5 (199410055468094) false = box30502_13_gram48_left := by decide +kernel

private def box30502_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram48_run32 0 0 0 5 (199410055468094) true).map Grid.toRows)
private def box30502_13_gram48_right : Option (Grid 12) := box30502_13_gram48_rightRows.map Grid.ofRows
private theorem box30502_13_gram48_right_eq : splitChild? row30502Orientation.signs box30502_13_gram48_run32 0 0 0 5 (199410055468094) true = box30502_13_gram48_right := by decide +kernel

private def box30502_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram48_left.bind (run row30502Orientation.signs 32 0x91a7a197918661b5a975a19471949174a954a5b3a9539753b15381b2b38254718261b62182b0b680816071603160b32063b89586918661b574a5a375b265a5b38073b15381b2b382b1828732b03287618261b0515431b621b68085608160b32031204395a375b265a5b3807381b2b382b1828732547187618261b0515431b621b68081607160216061507620b3203120a5974375b26580739753745381b2b182605275328761b051b621b68081607160615021505320))).map Grid.toRows)
private def box30502_13_gram49_run0 : Option (Grid 12) := box30502_13_gram49_run0Rows.map Grid.ofRows
private theorem box30502_13_gram49_run0_eq : (box30502_13_gram48_left.bind (run row30502Orientation.signs 32 0x91a7a197918661b5a975a19471949174a954a5b3a9539753b15381b2b38254718261b62182b0b680816071603160b32063b89586918661b574a5a375b265a5b38073b15381b2b382b1828732b03287618261b0515431b621b68085608160b32031204395a375b265a5b3807381b2b382b1828732547187618261b0515431b621b68081607160216061507620b3203120a5974375b26580739753745381b2b182605275328761b051b621b68081607160615021505320)) = box30502_13_gram49_run0 := by decide +kernel

private def box30502_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram49_run0.bind (run row30502Orientation.signs 32 0x91a7a197918661b5a975a19471949174a954a5b3a9539753b15381b2b38254718261b62182b0b680816071603160b32063b89586918661b574a5a375b265a5b38073b15381b2b382b1828732b03287618261b0515431b621b68085608160b32031204395a375b265a5b3807381b2b382b18287325471))).map Grid.toRows)
private def box30502_13_gram49_run32 : Option (Grid 12) := box30502_13_gram49_run32Rows.map Grid.ofRows
private theorem box30502_13_gram49_run32_eq : (box30502_13_gram49_run0.bind (run row30502Orientation.signs 32 0x91a7a197918661b5a975a19471949174a954a5b3a9539753b15381b2b38254718261b62182b0b680816071603160b32063b89586918661b574a5a375b265a5b38073b15381b2b382b1828732b03287618261b0515431b621b68085608160b32031204395a375b265a5b3807381b2b382b18287325471)) = box30502_13_gram49_run32 := by decide +kernel

private def box30502_13_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram49_run32.bind (run row30502Orientation.signs 27 0x91a7a197918661b5a975a19471949174a954a5b3a9539753b15381b2b38254718261b62182b0b680816071603160b32063b895869186))).map Grid.toRows)
private def box30502_13_gram49_run64 : Option (Grid 12) := box30502_13_gram49_run64Rows.map Grid.ofRows
private theorem box30502_13_gram49_run64_eq : (box30502_13_gram49_run32.bind (run row30502Orientation.signs 27 0x91a7a197918661b5a975a19471949174a954a5b3a9539753b15381b2b38254718261b62182b0b680816071603160b32063b895869186)) = box30502_13_gram49_run64 := by decide +kernel

private theorem box30502_13_gram49_run : box30502_13_gram48_left.bind (run row30502Orientation.signs 91 0x91a7a197918661b5a975a19471949174a954a5b3a9539753b15381b2b38254718261b62182b0b680816071603160b32063b89586918661b574a5a375b265a5b38073b15381b2b382b1828732b03287618261b0515431b621b68085608160b32031204395a375b265a5b3807381b2b382b1828732547187618261b0515431b621b68081607160216061507620b3203120a5974375b26580739753745381b2b182605275328761b051b621b68081607160615021505320) = box30502_13_gram49_run64 :=
  run_from_eq row30502Orientation.signs 32 59 0x91a7a197918661b5a975a19471949174a954a5b3a9539753b15381b2b38254718261b62182b0b680816071603160b32063b89586918661b574a5a375b265a5b38073b15381b2b382b1828732b03287618261b0515431b621b68085608160b32031204395a375b265a5b3807381b2b382b1828732547187618261b0515431b621b68081607160216061507620b3203120a5974375b26580739753745381b2b182605275328761b051b621b68081607160615021505320 box30502_13_gram49_run0_eq (run_from_eq row30502Orientation.signs 32 27 0x91a7a197918661b5a975a19471949174a954a5b3a9539753b15381b2b38254718261b62182b0b680816071603160b32063b89586918661b574a5a375b265a5b38073b15381b2b382b1828732b03287618261b0515431b621b68085608160b32031204395a375b265a5b3807381b2b382b18287325471 box30502_13_gram49_run32_eq (box30502_13_gram49_run64_eq))

def box30502_13_gram49 : Tree 12 := .close 91 0x91a7a197918661b5a975a19471949174a954a5b3a9539753b15381b2b38254718261b62182b0b680816071603160b32063b89586918661b574a5a375b265a5b38073b15381b2b382b1828732b03287618261b0515431b621b68085608160b32031204395a375b265a5b3807381b2b382b1828732547187618261b0515431b621b68081607160216061507620b3203120a5974375b26580739753745381b2b182605275328761b051b621b68081607160615021505320
private theorem box30502_13_gram49_checked : box30502_13_gram49.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram49_run (by decide +kernel)

private def box30502_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram48_right.bind (run row30502Orientation.signs 32 0x917497537453547174ba9586918661b54395b453745381b2b382b182b73282615431b621b68085608160b320958661b531b54395b265807381b2b382b182873287618261b0515431b621b68085608160b3203120958661b54395b265807381b2b1828732547187618261b0515431b621b680856081607160216076203120958661b57495b265807381b2b182605275328761b051b621b68085608160215085205320))).map Grid.toRows)
private def box30502_13_gram50_run0 : Option (Grid 12) := box30502_13_gram50_run0Rows.map Grid.ofRows
private theorem box30502_13_gram50_run0_eq : (box30502_13_gram48_right.bind (run row30502Orientation.signs 32 0x917497537453547174ba9586918661b54395b453745381b2b382b182b73282615431b621b68085608160b320958661b531b54395b265807381b2b382b182873287618261b0515431b621b68085608160b3203120958661b54395b265807381b2b1828732547187618261b0515431b621b680856081607160216076203120958661b57495b265807381b2b182605275328761b051b621b68085608160215085205320)) = box30502_13_gram50_run0 := by decide +kernel

private def box30502_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram50_run0.bind (run row30502Orientation.signs 32 0x917497537453547174ba9586918661b54395b453745381b2b382b182b73282615431b621b68085608160b320958661b531b54395b265807381b2b382b182873287618261b0515431b621b68085608160b3203120958661b54395b265807381b2b182))).map Grid.toRows)
private def box30502_13_gram50_run32 : Option (Grid 12) := box30502_13_gram50_run32Rows.map Grid.ofRows
private theorem box30502_13_gram50_run32_eq : (box30502_13_gram50_run0.bind (run row30502Orientation.signs 32 0x917497537453547174ba9586918661b54395b453745381b2b382b182b73282615431b621b68085608160b320958661b531b54395b265807381b2b382b182873287618261b0515431b621b68085608160b3203120958661b54395b265807381b2b182)) = box30502_13_gram50_run32 := by decide +kernel

private def box30502_13_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram50_run32.bind (run row30502Orientation.signs 17 0x917497537453547174ba9586918661b54395b453745381b2b382b182b73282615431))).map Grid.toRows)
private def box30502_13_gram50_run64 : Option (Grid 12) := box30502_13_gram50_run64Rows.map Grid.ofRows
private theorem box30502_13_gram50_run64_eq : (box30502_13_gram50_run32.bind (run row30502Orientation.signs 17 0x917497537453547174ba9586918661b54395b453745381b2b382b182b73282615431)) = box30502_13_gram50_run64 := by decide +kernel

private theorem box30502_13_gram50_run : box30502_13_gram48_right.bind (run row30502Orientation.signs 81 0x917497537453547174ba9586918661b54395b453745381b2b382b182b73282615431b621b68085608160b320958661b531b54395b265807381b2b382b182873287618261b0515431b621b68085608160b3203120958661b54395b265807381b2b1828732547187618261b0515431b621b680856081607160216076203120958661b57495b265807381b2b182605275328761b051b621b68085608160215085205320) = box30502_13_gram50_run64 :=
  run_from_eq row30502Orientation.signs 32 49 0x917497537453547174ba9586918661b54395b453745381b2b382b182b73282615431b621b68085608160b320958661b531b54395b265807381b2b382b182873287618261b0515431b621b68085608160b3203120958661b54395b265807381b2b1828732547187618261b0515431b621b680856081607160216076203120958661b57495b265807381b2b182605275328761b051b621b68085608160215085205320 box30502_13_gram50_run0_eq (run_from_eq row30502Orientation.signs 32 17 0x917497537453547174ba9586918661b54395b453745381b2b382b182b73282615431b621b68085608160b320958661b531b54395b265807381b2b382b182873287618261b0515431b621b68085608160b3203120958661b54395b265807381b2b182 box30502_13_gram50_run32_eq (box30502_13_gram50_run64_eq))

def box30502_13_gram50 : Tree 12 := .close 81 0x917497537453547174ba9586918661b54395b453745381b2b382b182b73282615431b621b68085608160b320958661b531b54395b265807381b2b382b182873287618261b0515431b621b68085608160b3203120958661b54395b265807381b2b1828732547187618261b0515431b621b680856081607160216076203120958661b57495b265807381b2b182605275328761b051b621b68085608160215085205320
private theorem box30502_13_gram50_checked : box30502_13_gram50.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram50_run (by decide +kernel)

def box30502_13_gram48 : Tree 12 := .split 38 0x807381b2b182b0828761b0518160b265807381b28761b621b680b182b0518160807381b2b1828732876181607160a3954395437561758073876171607620a597549797538732753270325320 0 5 (199410055468094) box30502_13_gram49 box30502_13_gram50
private theorem box30502_13_gram48_checked : box30502_13_gram48.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram48_run box30502_13_gram48_left_eq box30502_13_gram48_right_eq box30502_13_gram49_checked box30502_13_gram50_checked

private def box30502_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram47_right.bind (run row30502Orientation.signs 22 0xb680b082b0518073b18287618160807381b2b182876161757160762054978593986363528732753270325320))).map Grid.toRows)
private def box30502_13_gram51_run0 : Option (Grid 12) := box30502_13_gram51_run0Rows.map Grid.ofRows
private theorem box30502_13_gram51_run0_eq : (box30502_13_gram47_right.bind (run row30502Orientation.signs 22 0xb680b082b0518073b18287618160807381b2b182876161757160762054978593986363528732753270325320)) = box30502_13_gram51_run0 := by decide +kernel

private theorem box30502_13_gram51_run : box30502_13_gram47_right.bind (run row30502Orientation.signs 22 0xb680b082b0518073b18287618160807381b2b182876161757160762054978593986363528732753270325320) = box30502_13_gram51_run0 :=
  box30502_13_gram51_run0_eq

private def box30502_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram51_run0 0 0 0 5 (199410055468094) false).map Grid.toRows)
private def box30502_13_gram51_left : Option (Grid 12) := box30502_13_gram51_leftRows.map Grid.ofRows
private theorem box30502_13_gram51_left_eq : splitChild? row30502Orientation.signs box30502_13_gram51_run0 0 0 0 5 (199410055468094) false = box30502_13_gram51_left := by decide +kernel

private def box30502_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram51_run0 0 0 0 5 (199410055468094) true).map Grid.toRows)
private def box30502_13_gram51_right : Option (Grid 12) := box30502_13_gram51_rightRows.map Grid.ofRows
private theorem box30502_13_gram51_right_eq : splitChild? row30502Orientation.signs box30502_13_gram51_run0 0 0 0 5 (199410055468094) true = box30502_13_gram51_right := by decide +kernel

private def box30502_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram51_left.bind (run row30502Orientation.signs 32 0x9174975374535471716074ba918661b5b453745381b2b382b182b73282615431b621b6808160b3204395b265807381b2b382b182873287618261b0515431b621b6808160b320312095864395b265b065807381b2b182876182615431b621b68085608160716021606150762031204375b265807381b2b182605275328761b051b6217160615021505320))).map Grid.toRows)
private def box30502_13_gram52_run0 : Option (Grid 12) := box30502_13_gram52_run0Rows.map Grid.ofRows
private theorem box30502_13_gram52_run0_eq : (box30502_13_gram51_left.bind (run row30502Orientation.signs 32 0x9174975374535471716074ba918661b5b453745381b2b382b182b73282615431b621b6808160b3204395b265807381b2b382b182873287618261b0515431b621b6808160b320312095864395b265b065807381b2b182876182615431b621b68085608160716021606150762031204375b265807381b2b182605275328761b051b6217160615021505320)) = box30502_13_gram52_run0 := by decide +kernel

private def box30502_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram52_run0.bind (run row30502Orientation.signs 32 0x9174975374535471716074ba918661b5b453745381b2b382b182b73282615431b621b6808160b3204395b265807381b2b382b182873287618261b0515431b621b6808160b32031209586))).map Grid.toRows)
private def box30502_13_gram52_run32 : Option (Grid 12) := box30502_13_gram52_run32Rows.map Grid.ofRows
private theorem box30502_13_gram52_run32_eq : (box30502_13_gram52_run0.bind (run row30502Orientation.signs 32 0x9174975374535471716074ba918661b5b453745381b2b382b182b73282615431b621b6808160b3204395b265807381b2b382b182873287618261b0515431b621b6808160b32031209586)) = box30502_13_gram52_run32 := by decide +kernel

private def box30502_13_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram52_run32.bind (run row30502Orientation.signs 5 0x91749753745354717160))).map Grid.toRows)
private def box30502_13_gram52_run64 : Option (Grid 12) := box30502_13_gram52_run64Rows.map Grid.ofRows
private theorem box30502_13_gram52_run64_eq : (box30502_13_gram52_run32.bind (run row30502Orientation.signs 5 0x91749753745354717160)) = box30502_13_gram52_run64 := by decide +kernel

private theorem box30502_13_gram52_run : box30502_13_gram51_left.bind (run row30502Orientation.signs 69 0x9174975374535471716074ba918661b5b453745381b2b382b182b73282615431b621b6808160b3204395b265807381b2b382b182873287618261b0515431b621b6808160b320312095864395b265b065807381b2b182876182615431b621b68085608160716021606150762031204375b265807381b2b182605275328761b051b6217160615021505320) = box30502_13_gram52_run64 :=
  run_from_eq row30502Orientation.signs 32 37 0x9174975374535471716074ba918661b5b453745381b2b382b182b73282615431b621b6808160b3204395b265807381b2b382b182873287618261b0515431b621b6808160b320312095864395b265b065807381b2b182876182615431b621b68085608160716021606150762031204375b265807381b2b182605275328761b051b6217160615021505320 box30502_13_gram52_run0_eq (run_from_eq row30502Orientation.signs 32 5 0x9174975374535471716074ba918661b5b453745381b2b382b182b73282615431b621b6808160b3204395b265807381b2b382b182873287618261b0515431b621b6808160b32031209586 box30502_13_gram52_run32_eq (box30502_13_gram52_run64_eq))

def box30502_13_gram52 : Tree 12 := .close 69 0x9174975374535471716074ba918661b5b453745381b2b382b182b73282615431b621b6808160b3204395b265807381b2b382b182873287618261b0515431b621b6808160b320312095864395b265b065807381b2b182876182615431b621b68085608160716021606150762031204375b265807381b2b182605275328761b051b6217160615021505320
private theorem box30502_13_gram52_checked : box30502_13_gram52.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram52_run (by decide +kernel)

private def box30502_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram51_right.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b082873287618261b0515431b621b68085608160b320958661b54395b265807381b2b18287328261b0515431b621b680856081603120a59795864395b265807381b2b18287618261b0515431b621b6808560816071602160615076203120958643954375b2658073856381b2b1826352605275328761b621856081607160615021505320))).map Grid.toRows)
private def box30502_13_gram53_run0 : Option (Grid 12) := box30502_13_gram53_run0Rows.map Grid.ofRows
private theorem box30502_13_gram53_run0_eq : (box30502_13_gram51_right.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b082873287618261b0515431b621b68085608160b320958661b54395b265807381b2b18287328261b0515431b621b680856081603120a59795864395b265807381b2b18287618261b0515431b621b6808560816071602160615076203120958643954375b2658073856381b2b1826352605275328761b621856081607160615021505320)) = box30502_13_gram53_run0 := by decide +kernel

private def box30502_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram53_run0.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b082873287618261b0515431b621b68085608160b320958661b54395b265807381b2b18287328261b0515431b621b680856081603120a59795864395b265807381b2b182))).map Grid.toRows)
private def box30502_13_gram53_run32 : Option (Grid 12) := box30502_13_gram53_run32Rows.map Grid.ofRows
private theorem box30502_13_gram53_run32_eq : (box30502_13_gram53_run0.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b082873287618261b0515431b621b68085608160b320958661b54395b265807381b2b18287328261b0515431b621b680856081603120a59795864395b265807381b2b182)) = box30502_13_gram53_run32 := by decide +kernel

private def box30502_13_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram53_run32.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b0828732))).map Grid.toRows)
private def box30502_13_gram53_run64 : Option (Grid 12) := box30502_13_gram53_run64Rows.map Grid.ofRows
private theorem box30502_13_gram53_run64_eq : (box30502_13_gram53_run32.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b0828732)) = box30502_13_gram53_run64 := by decide +kernel

private def box30502_13_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram53_run64.bind (run row30502Orientation.signs 5 0x71b9b7a9b9a7918661b5))).map Grid.toRows)
private def box30502_13_gram53_run96 : Option (Grid 12) := box30502_13_gram53_run96Rows.map Grid.ofRows
private theorem box30502_13_gram53_run96_eq : (box30502_13_gram53_run64.bind (run row30502Orientation.signs 5 0x71b9b7a9b9a7918661b5)) = box30502_13_gram53_run96 := by decide +kernel

private theorem box30502_13_gram53_run : box30502_13_gram51_right.bind (run row30502Orientation.signs 101 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b082873287618261b0515431b621b68085608160b320958661b54395b265807381b2b18287328261b0515431b621b680856081603120a59795864395b265807381b2b18287618261b0515431b621b6808560816071602160615076203120958643954375b2658073856381b2b1826352605275328761b621856081607160615021505320) = box30502_13_gram53_run96 :=
  run_from_eq row30502Orientation.signs 32 69 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b082873287618261b0515431b621b68085608160b320958661b54395b265807381b2b18287328261b0515431b621b680856081603120a59795864395b265807381b2b18287618261b0515431b621b6808560816071602160615076203120958643954375b2658073856381b2b1826352605275328761b621856081607160615021505320 box30502_13_gram53_run0_eq (run_from_eq row30502Orientation.signs 32 37 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b082873287618261b0515431b621b68085608160b320958661b54395b265807381b2b18287328261b0515431b621b680856081603120a59795864395b265807381b2b182 box30502_13_gram53_run32_eq (run_from_eq row30502Orientation.signs 32 5 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b0828732 box30502_13_gram53_run64_eq (box30502_13_gram53_run96_eq)))

def box30502_13_gram53 : Tree 12 := .close 101 0x71b9b7a9b9a7918661b59174a954a5b3b983745381b2b382b18254718261b68061808160b720b32074baa3b79586b79574954395b765b265b98380739753b45381b2b382b182b082873287618261b0515431b621b68085608160b320958661b54395b265807381b2b18287328261b0515431b621b680856081603120a59795864395b265807381b2b18287618261b0515431b621b6808560816071602160615076203120958643954375b2658073856381b2b1826352605275328761b621856081607160615021505320
private theorem box30502_13_gram53_checked : box30502_13_gram53.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram53_run (by decide +kernel)

def box30502_13_gram51 : Tree 12 := .split 22 0xb680b082b0518073b18287618160807381b2b182876161757160762054978593986363528732753270325320 0 5 (199410055468094) box30502_13_gram52 box30502_13_gram53
private theorem box30502_13_gram51_checked : box30502_13_gram51.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram51_run box30502_13_gram51_left_eq box30502_13_gram51_right_eq box30502_13_gram52_checked box30502_13_gram53_checked

def box30502_13_gram47 : Tree 12 := .split 4 0x216081b260522150 2 3 (103042240583208) box30502_13_gram48 box30502_13_gram51
private theorem box30502_13_gram47_checked : box30502_13_gram47.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram47_run box30502_13_gram47_left_eq box30502_13_gram47_right_eq box30502_13_gram48_checked box30502_13_gram51_checked

def box30502_13_gram39 : Tree 12 := .split 8 0xb082b051b18281608120819398323120 0 5 (189860125100616) box30502_13_gram40 box30502_13_gram47
theorem box30502_13_gram39_checked : box30502_13_gram39.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram39_run box30502_13_gram39_left_eq box30502_13_gram39_right_eq box30502_13_gram40_checked box30502_13_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
