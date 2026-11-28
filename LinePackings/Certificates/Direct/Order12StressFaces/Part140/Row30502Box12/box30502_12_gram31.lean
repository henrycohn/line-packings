module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds

/-! # Gram checks for row 30502 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram19_right.bind (run row30502Orientation.signs 4 0x8120819398323120))).map Grid.toRows)
private def box30502_12_gram31_run0 : Option (Grid 12) := box30502_12_gram31_run0Rows.map Grid.ofRows
private theorem box30502_12_gram31_run0_eq : (box30502_12_gram19_right.bind (run row30502Orientation.signs 4 0x8120819398323120)) = box30502_12_gram31_run0 := by decide +kernel

private theorem box30502_12_gram31_run : box30502_12_gram19_right.bind (run row30502Orientation.signs 4 0x8120819398323120) = box30502_12_gram31_run0 :=
  box30502_12_gram31_run0_eq

private def box30502_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram31_run0 0 0 0 5 (189422890477302) false).map Grid.toRows)
private def box30502_12_gram31_left : Option (Grid 12) := box30502_12_gram31_leftRows.map Grid.ofRows
private theorem box30502_12_gram31_left_eq : splitChild? row30502Orientation.signs box30502_12_gram31_run0 0 0 0 5 (189422890477302) false = box30502_12_gram31_left := by decide +kernel

private def box30502_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram31_run0 0 0 0 5 (189422890477302) true).map Grid.toRows)
private def box30502_12_gram31_right : Option (Grid 12) := box30502_12_gram31_rightRows.map Grid.ofRows
private theorem box30502_12_gram31_right_eq : splitChild? row30502Orientation.signs box30502_12_gram31_run0 0 0 0 5 (189422890477302) true = box30502_12_gram31_right := by decide +kernel

private def box30502_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram31_left.bind (run row30502Orientation.signs 7 0xb051b18261528160216060522150))).map Grid.toRows)
private def box30502_12_gram32_run0 : Option (Grid 12) := box30502_12_gram32_run0Rows.map Grid.ofRows
private theorem box30502_12_gram32_run0_eq : (box30502_12_gram31_left.bind (run row30502Orientation.signs 7 0xb051b18261528160216060522150)) = box30502_12_gram32_run0 := by decide +kernel

private theorem box30502_12_gram32_run : box30502_12_gram31_left.bind (run row30502Orientation.signs 7 0xb051b18261528160216060522150) = box30502_12_gram32_run0 :=
  box30502_12_gram32_run0_eq

private def box30502_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram32_run0 0 0 2 3 (102827631686452) false).map Grid.toRows)
private def box30502_12_gram32_left : Option (Grid 12) := box30502_12_gram32_leftRows.map Grid.ofRows
private theorem box30502_12_gram32_left_eq : splitChild? row30502Orientation.signs box30502_12_gram32_run0 0 0 2 3 (102827631686452) false = box30502_12_gram32_left := by decide +kernel

private def box30502_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram32_run0 0 0 2 3 (102827631686452) true).map Grid.toRows)
private def box30502_12_gram32_right : Option (Grid 12) := box30502_12_gram32_rightRows.map Grid.ofRows
private theorem box30502_12_gram32_right_eq : splitChild? row30502Orientation.signs box30502_12_gram32_run0 0 0 2 3 (102827631686452) true = box30502_12_gram32_right := by decide +kernel

private def box30502_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram32_left.bind (run row30502Orientation.signs 5 0xb320b0827032b621b680))).map Grid.toRows)
private def box30502_12_gram33_run0 : Option (Grid 12) := box30502_12_gram33_run0Rows.map Grid.ofRows
private theorem box30502_12_gram33_run0_eq : (box30502_12_gram32_left.bind (run row30502Orientation.signs 5 0xb320b0827032b621b680)) = box30502_12_gram33_run0 := by decide +kernel

private theorem box30502_12_gram33_run : box30502_12_gram32_left.bind (run row30502Orientation.signs 5 0xb320b0827032b621b680) = box30502_12_gram33_run0 :=
  box30502_12_gram33_run0_eq

private def box30502_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram33_run0 0 0 0 5 (179839060751633) false).map Grid.toRows)
private def box30502_12_gram33_left : Option (Grid 12) := box30502_12_gram33_leftRows.map Grid.ofRows
private theorem box30502_12_gram33_left_eq : splitChild? row30502Orientation.signs box30502_12_gram33_run0 0 0 0 5 (179839060751633) false = box30502_12_gram33_left := by decide +kernel

private def box30502_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram33_run0 0 0 0 5 (179839060751633) true).map Grid.toRows)
private def box30502_12_gram33_right : Option (Grid 12) := box30502_12_gram33_rightRows.map Grid.ofRows
private theorem box30502_12_gram33_right_eq : splitChild? row30502Orientation.signs box30502_12_gram33_run0 0 0 0 5 (179839060751633) true = box30502_12_gram33_right := by decide +kernel

private def box30502_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram33_left.bind (run row30502Orientation.signs 22 0xb2313160b23063b832b882b3b153b38221606150b3203120b386b26563526052b051b621b160615021505320))).map Grid.toRows)
private def box30502_12_gram34_run0 : Option (Grid 12) := box30502_12_gram34_run0Rows.map Grid.ofRows
private theorem box30502_12_gram34_run0_eq : (box30502_12_gram33_left.bind (run row30502Orientation.signs 22 0xb2313160b23063b832b882b3b153b38221606150b3203120b386b26563526052b051b621b160615021505320)) = box30502_12_gram34_run0 := by decide +kernel

private theorem box30502_12_gram34_run : box30502_12_gram33_left.bind (run row30502Orientation.signs 22 0xb2313160b23063b832b882b3b153b38221606150b3203120b386b26563526052b051b621b160615021505320) = box30502_12_gram34_run0 :=
  box30502_12_gram34_run0_eq

def box30502_12_gram34 : Tree 12 := .close 22 0xb2313160b23063b832b882b3b153b38221606150b3203120b386b26563526052b051b621b160615021505320
private theorem box30502_12_gram34_checked : box30502_12_gram34.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram34_run (by decide +kernel)

private def box30502_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram33_right.bind (run row30502Orientation.signs 32 0x6083807380b287328261b061873182b0b6808160316063b8b265b065b6838073b15381b2b382b18287328761b0518731b621b160816071603160216061507620b3206320312063b8b265b06581b260528761b051b621b1607160615021505320))).map Grid.toRows)
private def box30502_12_gram35_run0 : Option (Grid 12) := box30502_12_gram35_run0Rows.map Grid.ofRows
private theorem box30502_12_gram35_run0_eq : (box30502_12_gram33_right.bind (run row30502Orientation.signs 32 0x6083807380b287328261b061873182b0b6808160316063b8b265b065b6838073b15381b2b382b18287328761b0518731b621b160816071603160216061507620b3206320312063b8b265b06581b260528761b051b621b1607160615021505320)) = box30502_12_gram35_run0 := by decide +kernel

private def box30502_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram35_run0.bind (run row30502Orientation.signs 16 0x6083807380b287328261b061873182b0b6808160316063b8b265b065b6838073))).map Grid.toRows)
private def box30502_12_gram35_run32 : Option (Grid 12) := box30502_12_gram35_run32Rows.map Grid.ofRows
private theorem box30502_12_gram35_run32_eq : (box30502_12_gram35_run0.bind (run row30502Orientation.signs 16 0x6083807380b287328261b061873182b0b6808160316063b8b265b065b6838073)) = box30502_12_gram35_run32 := by decide +kernel

private theorem box30502_12_gram35_run : box30502_12_gram33_right.bind (run row30502Orientation.signs 48 0x6083807380b287328261b061873182b0b6808160316063b8b265b065b6838073b15381b2b382b18287328761b0518731b621b160816071603160216061507620b3206320312063b8b265b06581b260528761b051b621b1607160615021505320) = box30502_12_gram35_run32 :=
  run_from_eq row30502Orientation.signs 32 16 0x6083807380b287328261b061873182b0b6808160316063b8b265b065b6838073b15381b2b382b18287328761b0518731b621b160816071603160216061507620b3206320312063b8b265b06581b260528761b051b621b1607160615021505320 box30502_12_gram35_run0_eq (box30502_12_gram35_run32_eq)

def box30502_12_gram35 : Tree 12 := .close 48 0x6083807380b287328261b061873182b0b6808160316063b8b265b065b6838073b15381b2b382b18287328761b0518731b621b160816071603160216061507620b3206320312063b8b265b06581b260528761b051b621b1607160615021505320
private theorem box30502_12_gram35_checked : box30502_12_gram35.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram35_run (by decide +kernel)

def box30502_12_gram33 : Tree 12 := .split 5 0xb320b0827032b621b680 0 5 (179839060751633) box30502_12_gram34 box30502_12_gram35
private theorem box30502_12_gram33_checked : box30502_12_gram33.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram33_run box30502_12_gram33_left_eq box30502_12_gram33_right_eq box30502_12_gram34_checked box30502_12_gram35_checked

private def box30502_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram32_right.bind (run row30502Orientation.signs 32 0x4395543143955431b680b3204395b265b082b0515431b621b680b1604395b265a974b082b0515431b621b680b1604375b265b051b621b160a59754979753b08275327032b621b68053203120))).map Grid.toRows)
private def box30502_12_gram36_run0 : Option (Grid 12) := box30502_12_gram36_run0Rows.map Grid.ofRows
private theorem box30502_12_gram36_run0_eq : (box30502_12_gram32_right.bind (run row30502Orientation.signs 32 0x4395543143955431b680b3204395b265b082b0515431b621b680b1604395b265a974b082b0515431b621b680b1604375b265b051b621b160a59754979753b08275327032b621b68053203120)) = box30502_12_gram36_run0 := by decide +kernel

private def box30502_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram36_run0.bind (run row30502Orientation.signs 6 0x4395543143955431b680b320))).map Grid.toRows)
private def box30502_12_gram36_run32 : Option (Grid 12) := box30502_12_gram36_run32Rows.map Grid.ofRows
private theorem box30502_12_gram36_run32_eq : (box30502_12_gram36_run0.bind (run row30502Orientation.signs 6 0x4395543143955431b680b320)) = box30502_12_gram36_run32 := by decide +kernel

private theorem box30502_12_gram36_run : box30502_12_gram32_right.bind (run row30502Orientation.signs 38 0x4395543143955431b680b3204395b265b082b0515431b621b680b1604395b265a974b082b0515431b621b680b1604375b265b051b621b160a59754979753b08275327032b621b68053203120) = box30502_12_gram36_run32 :=
  run_from_eq row30502Orientation.signs 32 6 0x4395543143955431b680b3204395b265b082b0515431b621b680b1604395b265a974b082b0515431b621b680b1604375b265b051b621b160a59754979753b08275327032b621b68053203120 box30502_12_gram36_run0_eq (box30502_12_gram36_run32_eq)

private def box30502_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram36_run32 0 0 0 5 (179839060751633) false).map Grid.toRows)
private def box30502_12_gram36_left : Option (Grid 12) := box30502_12_gram36_leftRows.map Grid.ofRows
private theorem box30502_12_gram36_left_eq : splitChild? row30502Orientation.signs box30502_12_gram36_run32 0 0 0 5 (179839060751633) false = box30502_12_gram36_left := by decide +kernel

private def box30502_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram36_run32 0 0 0 5 (179839060751633) true).map Grid.toRows)
private def box30502_12_gram36_right : Option (Grid 12) := box30502_12_gram36_rightRows.map Grid.ofRows
private theorem box30502_12_gram36_right_eq : splitChild? row30502Orientation.signs box30502_12_gram36_run32 0 0 0 5 (179839060751633) true = box30502_12_gram36_right := by decide +kernel

private def box30502_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram36_left.bind (run row30502Orientation.signs 32 0xb9a7a954a5b3b983b783b753b38287328761a341543182b08160716031607630b320312063b8a197b38691864395b265b065a954a15480939863906381b2b1625431b621b680b16071603160216061507620b320632063b8a3979075b26597536052b051b621b1606150215075205320))).map Grid.toRows)
private def box30502_12_gram37_run0 : Option (Grid 12) := box30502_12_gram37_run0Rows.map Grid.ofRows
private theorem box30502_12_gram37_run0_eq : (box30502_12_gram36_left.bind (run row30502Orientation.signs 32 0xb9a7a954a5b3b983b783b753b38287328761a341543182b08160716031607630b320312063b8a197b38691864395b265b065a954a15480939863906381b2b1625431b621b680b16071603160216061507620b320632063b8a3979075b26597536052b051b621b1606150215075205320)) = box30502_12_gram37_run0 := by decide +kernel

private def box30502_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram37_run0.bind (run row30502Orientation.signs 24 0xb9a7a954a5b3b983b783b753b38287328761a341543182b08160716031607630b320312063b8a197b38691864395b265))).map Grid.toRows)
private def box30502_12_gram37_run32 : Option (Grid 12) := box30502_12_gram37_run32Rows.map Grid.ofRows
private theorem box30502_12_gram37_run32_eq : (box30502_12_gram37_run0.bind (run row30502Orientation.signs 24 0xb9a7a954a5b3b983b783b753b38287328761a341543182b08160716031607630b320312063b8a197b38691864395b265)) = box30502_12_gram37_run32 := by decide +kernel

private theorem box30502_12_gram37_run : box30502_12_gram36_left.bind (run row30502Orientation.signs 56 0xb9a7a954a5b3b983b783b753b38287328761a341543182b08160716031607630b320312063b8a197b38691864395b265b065a954a15480939863906381b2b1625431b621b680b16071603160216061507620b320632063b8a3979075b26597536052b051b621b1606150215075205320) = box30502_12_gram37_run32 :=
  run_from_eq row30502Orientation.signs 32 24 0xb9a7a954a5b3b983b783b753b38287328761a341543182b08160716031607630b320312063b8a197b38691864395b265b065a954a15480939863906381b2b1625431b621b680b16071603160216061507620b320632063b8a3979075b26597536052b051b621b1606150215075205320 box30502_12_gram37_run0_eq (box30502_12_gram37_run32_eq)

def box30502_12_gram37 : Tree 12 := .close 56 0xb9a7a954a5b3b983b783b753b38287328761a341543182b08160716031607630b320312063b8a197b38691864395b265b065a954a15480939863906381b2b1625431b621b680b16071603160216061507620b320632063b8a3979075b26597536052b051b621b1606150215075205320
private theorem box30502_12_gram37_checked : box30502_12_gram37.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram37_run (by decide +kernel)

private def box30502_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram36_right.bind (run row30502Orientation.signs 30 0x705275b9b7a9b9a7a954a5b3b983b753b38254313160b320312063b8a397b3864395a375b2659753635260527532b0515431b621b160615021505320))).map Grid.toRows)
private def box30502_12_gram38_run0 : Option (Grid 12) := box30502_12_gram38_run0Rows.map Grid.ofRows
private theorem box30502_12_gram38_run0_eq : (box30502_12_gram36_right.bind (run row30502Orientation.signs 30 0x705275b9b7a9b9a7a954a5b3b983b753b38254313160b320312063b8a397b3864395a375b2659753635260527532b0515431b621b160615021505320)) = box30502_12_gram38_run0 := by decide +kernel

private theorem box30502_12_gram38_run : box30502_12_gram36_right.bind (run row30502Orientation.signs 30 0x705275b9b7a9b9a7a954a5b3b983b753b38254313160b320312063b8a397b3864395a375b2659753635260527532b0515431b621b160615021505320) = box30502_12_gram38_run0 :=
  box30502_12_gram38_run0_eq

def box30502_12_gram38 : Tree 12 := .close 30 0x705275b9b7a9b9a7a954a5b3b983b753b38254313160b320312063b8a397b3864395a375b2659753635260527532b0515431b621b160615021505320
private theorem box30502_12_gram38_checked : box30502_12_gram38.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram38_run (by decide +kernel)

def box30502_12_gram36 : Tree 12 := .split 38 0x4395543143955431b680b3204395b265b082b0515431b621b680b1604395b265a974b082b0515431b621b680b1604375b265b051b621b160a59754979753b08275327032b621b68053203120 0 5 (179839060751633) box30502_12_gram37 box30502_12_gram38
private theorem box30502_12_gram36_checked : box30502_12_gram36.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram36_run box30502_12_gram36_left_eq box30502_12_gram36_right_eq box30502_12_gram37_checked box30502_12_gram38_checked

def box30502_12_gram32 : Tree 12 := .split 7 0xb051b18261528160216060522150 2 3 (102827631686452) box30502_12_gram33 box30502_12_gram36
private theorem box30502_12_gram32_checked : box30502_12_gram32.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram32_run box30502_12_gram32_left_eq box30502_12_gram32_right_eq box30502_12_gram33_checked box30502_12_gram36_checked

private def box30502_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram31_right.bind (run row30502Orientation.signs 6 0x81b2b1828160216060522150))).map Grid.toRows)
private def box30502_12_gram39_run0 : Option (Grid 12) := box30502_12_gram39_run0Rows.map Grid.ofRows
private theorem box30502_12_gram39_run0_eq : (box30502_12_gram31_right.bind (run row30502Orientation.signs 6 0x81b2b1828160216060522150)) = box30502_12_gram39_run0 := by decide +kernel

private theorem box30502_12_gram39_run : box30502_12_gram31_right.bind (run row30502Orientation.signs 6 0x81b2b1828160216060522150) = box30502_12_gram39_run0 :=
  box30502_12_gram39_run0_eq

private def box30502_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram39_run0 0 0 2 3 (102827631686452) false).map Grid.toRows)
private def box30502_12_gram39_left : Option (Grid 12) := box30502_12_gram39_leftRows.map Grid.ofRows
private theorem box30502_12_gram39_left_eq : splitChild? row30502Orientation.signs box30502_12_gram39_run0 0 0 2 3 (102827631686452) false = box30502_12_gram39_left := by decide +kernel

private def box30502_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram39_run0 0 0 2 3 (102827631686452) true).map Grid.toRows)
private def box30502_12_gram39_right : Option (Grid 12) := box30502_12_gram39_rightRows.map Grid.ofRows
private theorem box30502_12_gram39_right_eq : splitChild? row30502Orientation.signs box30502_12_gram39_run0 0 0 2 3 (102827631686452) true = box30502_12_gram39_right := by decide +kernel

private def box30502_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram39_left.bind (run row30502Orientation.signs 32 0xb265807381b2b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b2658073b0328761b051b621b68061b5b265807381b2b382b1828761b051b62181607160b32061b5b26581b2b182b680b26581b2b051b621b680b182b082b0518160807387328761716076207032))).map Grid.toRows)
private def box30502_12_gram40_run0 : Option (Grid 12) := box30502_12_gram40_run0Rows.map Grid.ofRows
private theorem box30502_12_gram40_run0_eq : (box30502_12_gram39_left.bind (run row30502Orientation.signs 32 0xb265807381b2b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b2658073b0328761b051b621b68061b5b265807381b2b382b1828761b051b62181607160b32061b5b26581b2b182b680b26581b2b051b621b680b182b082b0518160807387328761716076207032)) = box30502_12_gram40_run0 := by decide +kernel

private def box30502_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram40_run0.bind (run row30502Orientation.signs 32 0xb265807381b2b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b2658073b0328761b051b621b680))).map Grid.toRows)
private def box30502_12_gram40_run32 : Option (Grid 12) := box30502_12_gram40_run32Rows.map Grid.ofRows
private theorem box30502_12_gram40_run32_eq : (box30502_12_gram40_run0.bind (run row30502Orientation.signs 32 0xb265807381b2b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b2658073b0328761b051b621b680)) = box30502_12_gram40_run32 := by decide +kernel

private def box30502_12_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram40_run32.bind (run row30502Orientation.signs 20 0xb265807381b2b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680))).map Grid.toRows)
private def box30502_12_gram40_run64 : Option (Grid 12) := box30502_12_gram40_run64Rows.map Grid.ofRows
private theorem box30502_12_gram40_run64_eq : (box30502_12_gram40_run32.bind (run row30502Orientation.signs 20 0xb265807381b2b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680)) = box30502_12_gram40_run64 := by decide +kernel

private theorem box30502_12_gram40_run : box30502_12_gram39_left.bind (run row30502Orientation.signs 84 0xb265807381b2b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b2658073b0328761b051b621b68061b5b265807381b2b382b1828761b051b62181607160b32061b5b26581b2b182b680b26581b2b051b621b680b182b082b0518160807387328761716076207032) = box30502_12_gram40_run64 :=
  run_from_eq row30502Orientation.signs 32 52 0xb265807381b2b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b2658073b0328761b051b621b68061b5b265807381b2b382b1828761b051b62181607160b32061b5b26581b2b182b680b26581b2b051b621b680b182b082b0518160807387328761716076207032 box30502_12_gram40_run0_eq (run_from_eq row30502Orientation.signs 32 20 0xb265807381b2b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b2658073b0328761b051b621b680 box30502_12_gram40_run32_eq (box30502_12_gram40_run64_eq))

private def box30502_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram40_run64 0 0 0 5 (199006720202971) false).map Grid.toRows)
private def box30502_12_gram40_left : Option (Grid 12) := box30502_12_gram40_leftRows.map Grid.ofRows
private theorem box30502_12_gram40_left_eq : splitChild? row30502Orientation.signs box30502_12_gram40_run64 0 0 0 5 (199006720202971) false = box30502_12_gram40_left := by decide +kernel

private def box30502_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram40_run64 0 0 0 5 (199006720202971) true).map Grid.toRows)
private def box30502_12_gram40_right : Option (Grid 12) := box30502_12_gram40_rightRows.map Grid.ofRows
private theorem box30502_12_gram40_right_eq : splitChild? row30502Orientation.signs box30502_12_gram40_run64 0 0 0 5 (199006720202971) true = box30502_12_gram40_right := by decide +kernel

private def box30502_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram40_left.bind (run row30502Orientation.signs 32 0x60838073873263818261806187316180816071603160312063b8807381b2b182873287618261b621b160816021606150b3206320b26581b26052b051b6212150))).map Grid.toRows)
private def box30502_12_gram41_run0 : Option (Grid 12) := box30502_12_gram41_run0Rows.map Grid.ofRows
private theorem box30502_12_gram41_run0_eq : (box30502_12_gram40_left.bind (run row30502Orientation.signs 32 0x60838073873263818261806187316180816071603160312063b8807381b2b182873287618261b621b160816021606150b3206320b26581b26052b051b6212150)) = box30502_12_gram41_run0 := by decide +kernel

private theorem box30502_12_gram41_run : box30502_12_gram40_left.bind (run row30502Orientation.signs 32 0x60838073873263818261806187316180816071603160312063b8807381b2b182873287618261b621b160816021606150b3206320b26581b26052b051b6212150) = box30502_12_gram41_run0 :=
  box30502_12_gram41_run0_eq

def box30502_12_gram41 : Tree 12 := .close 32 0x60838073873263818261806187316180816071603160312063b8807381b2b182873287618261b621b160816021606150b3206320b26581b26052b051b6212150
private theorem box30502_12_gram41_checked : box30502_12_gram41.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram41_run (by decide +kernel)

private def box30502_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram40_right.bind (run row30502Orientation.signs 32 0xb082803282b1b061b68061802180b1608160823080738732b03287618261b0618061b68061808160807381b2b382b182873287618261816071602160762061b5b265807381b2b18260528761b621b680b1608160716061502150))).map Grid.toRows)
private def box30502_12_gram42_run0 : Option (Grid 12) := box30502_12_gram42_run0Rows.map Grid.ofRows
private theorem box30502_12_gram42_run0_eq : (box30502_12_gram40_right.bind (run row30502Orientation.signs 32 0xb082803282b1b061b68061802180b1608160823080738732b03287618261b0618061b68061808160807381b2b382b182873287618261816071602160762061b5b265807381b2b18260528761b621b680b1608160716061502150)) = box30502_12_gram42_run0 := by decide +kernel

private def box30502_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram42_run0.bind (run row30502Orientation.signs 13 0xb082803282b1b061b68061802180b1608160823080738732b032))).map Grid.toRows)
private def box30502_12_gram42_run32 : Option (Grid 12) := box30502_12_gram42_run32Rows.map Grid.ofRows
private theorem box30502_12_gram42_run32_eq : (box30502_12_gram42_run0.bind (run row30502Orientation.signs 13 0xb082803282b1b061b68061802180b1608160823080738732b032)) = box30502_12_gram42_run32 := by decide +kernel

private theorem box30502_12_gram42_run : box30502_12_gram40_right.bind (run row30502Orientation.signs 45 0xb082803282b1b061b68061802180b1608160823080738732b03287618261b0618061b68061808160807381b2b382b182873287618261816071602160762061b5b265807381b2b18260528761b621b680b1608160716061502150) = box30502_12_gram42_run32 :=
  run_from_eq row30502Orientation.signs 32 13 0xb082803282b1b061b68061802180b1608160823080738732b03287618261b0618061b68061808160807381b2b382b182873287618261816071602160762061b5b265807381b2b18260528761b621b680b1608160716061502150 box30502_12_gram42_run0_eq (box30502_12_gram42_run32_eq)

def box30502_12_gram42 : Tree 12 := .close 45 0xb082803282b1b061b68061802180b1608160823080738732b03287618261b0618061b68061808160807381b2b382b182873287618261816071602160762061b5b265807381b2b18260528761b621b680b1608160716061502150
private theorem box30502_12_gram42_checked : box30502_12_gram42.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram42_run (by decide +kernel)

def box30502_12_gram40 : Tree 12 := .split 84 0xb265807381b2b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b265807381b2b382b0328761b051b621b680b160716061b5b265807381b2b382b0328761b051b621b680b16061b5b2658073b0328761b051b621b68061b5b265807381b2b382b1828761b051b62181607160b32061b5b26581b2b182b680b26581b2b051b621b680b182b082b0518160807387328761716076207032 0 5 (199006720202971) box30502_12_gram41 box30502_12_gram42
private theorem box30502_12_gram40_checked : box30502_12_gram40.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram40_run box30502_12_gram40_left_eq box30502_12_gram40_right_eq box30502_12_gram41_checked box30502_12_gram42_checked

private def box30502_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram39_right.bind (run row30502Orientation.signs 32 0xb265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b680b265807381b2b1828761b051b621b6808160b2658073b1828761b051b621b6808160807381b2b1828761b0518160807381b2b18287618160716061758073876171607620859398328732753270325320))).map Grid.toRows)
private def box30502_12_gram43_run0 : Option (Grid 12) := box30502_12_gram43_run0Rows.map Grid.ofRows
private theorem box30502_12_gram43_run0_eq : (box30502_12_gram39_right.bind (run row30502Orientation.signs 32 0xb265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b680b265807381b2b1828761b051b621b6808160b2658073b1828761b051b621b6808160807381b2b1828761b0518160807381b2b18287618160716061758073876171607620859398328732753270325320)) = box30502_12_gram43_run0 := by decide +kernel

private def box30502_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram43_run0.bind (run row30502Orientation.signs 32 0xb265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b680b265807381b2b1828761b051b621b680))).map Grid.toRows)
private def box30502_12_gram43_run32 : Option (Grid 12) := box30502_12_gram43_run32Rows.map Grid.ofRows
private theorem box30502_12_gram43_run32_eq : (box30502_12_gram43_run0.bind (run row30502Orientation.signs 32 0xb265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b680b265807381b2b1828761b051b621b680)) = box30502_12_gram43_run32 := by decide +kernel

private def box30502_12_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram43_run32.bind (run row30502Orientation.signs 11 0xb265807381b2b1828761b051b621b6808160b2658073))).map Grid.toRows)
private def box30502_12_gram43_run64 : Option (Grid 12) := box30502_12_gram43_run64Rows.map Grid.ofRows
private theorem box30502_12_gram43_run64_eq : (box30502_12_gram43_run32.bind (run row30502Orientation.signs 11 0xb265807381b2b1828761b051b621b6808160b2658073)) = box30502_12_gram43_run64 := by decide +kernel

private theorem box30502_12_gram43_run : box30502_12_gram39_right.bind (run row30502Orientation.signs 75 0xb265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b680b265807381b2b1828761b051b621b6808160b2658073b1828761b051b621b6808160807381b2b1828761b0518160807381b2b18287618160716061758073876171607620859398328732753270325320) = box30502_12_gram43_run64 :=
  run_from_eq row30502Orientation.signs 32 43 0xb265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b680b265807381b2b1828761b051b621b6808160b2658073b1828761b051b621b6808160807381b2b1828761b0518160807381b2b18287618160716061758073876171607620859398328732753270325320 box30502_12_gram43_run0_eq (run_from_eq row30502Orientation.signs 32 11 0xb265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b680b265807381b2b1828761b051b621b680 box30502_12_gram43_run32_eq (box30502_12_gram43_run64_eq))

private def box30502_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram43_run64 0 0 0 5 (199006720202971) false).map Grid.toRows)
private def box30502_12_gram43_left : Option (Grid 12) := box30502_12_gram43_leftRows.map Grid.ofRows
private theorem box30502_12_gram43_left_eq : splitChild? row30502Orientation.signs box30502_12_gram43_run64 0 0 0 5 (199006720202971) false = box30502_12_gram43_left := by decide +kernel

private def box30502_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram43_run64 0 0 0 5 (199006720202971) true).map Grid.toRows)
private def box30502_12_gram43_right : Option (Grid 12) := box30502_12_gram43_rightRows.map Grid.ofRows
private theorem box30502_12_gram43_right_eq : splitChild? row30502Orientation.signs box30502_12_gram43_run64 0 0 0 5 (199006720202971) true = box30502_12_gram43_right := by decide +kernel

private def box30502_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram43_left.bind (run row30502Orientation.signs 32 0x2083807380b287328261b06182b0b68061b5b265807381b2b182b082873287618261b061b680b1608160b086b265807381b2b162873287618261b051b621b68081607160216061507620b265807381b2b18260528761b051b621716061502150))).map Grid.toRows)
private def box30502_12_gram44_run0 : Option (Grid 12) := box30502_12_gram44_run0Rows.map Grid.ofRows
private theorem box30502_12_gram44_run0_eq : (box30502_12_gram43_left.bind (run row30502Orientation.signs 32 0x2083807380b287328261b06182b0b68061b5b265807381b2b182b082873287618261b061b680b1608160b086b265807381b2b162873287618261b051b621b68081607160216061507620b265807381b2b18260528761b051b621716061502150)) = box30502_12_gram44_run0 := by decide +kernel

private def box30502_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram44_run0.bind (run row30502Orientation.signs 16 0x2083807380b287328261b06182b0b68061b5b265807381b2b182b08287328761))).map Grid.toRows)
private def box30502_12_gram44_run32 : Option (Grid 12) := box30502_12_gram44_run32Rows.map Grid.ofRows
private theorem box30502_12_gram44_run32_eq : (box30502_12_gram44_run0.bind (run row30502Orientation.signs 16 0x2083807380b287328261b06182b0b68061b5b265807381b2b182b08287328761)) = box30502_12_gram44_run32 := by decide +kernel

private theorem box30502_12_gram44_run : box30502_12_gram43_left.bind (run row30502Orientation.signs 48 0x2083807380b287328261b06182b0b68061b5b265807381b2b182b082873287618261b061b680b1608160b086b265807381b2b162873287618261b051b621b68081607160216061507620b265807381b2b18260528761b051b621716061502150) = box30502_12_gram44_run32 :=
  run_from_eq row30502Orientation.signs 32 16 0x2083807380b287328261b06182b0b68061b5b265807381b2b182b082873287618261b061b680b1608160b086b265807381b2b162873287618261b051b621b68081607160216061507620b265807381b2b18260528761b051b621716061502150 box30502_12_gram44_run0_eq (box30502_12_gram44_run32_eq)

def box30502_12_gram44 : Tree 12 := .close 48 0x2083807380b287328261b06182b0b68061b5b265807381b2b182b082873287618261b061b680b1608160b086b265807381b2b162873287618261b051b621b68081607160216061507620b265807381b2b18260528761b051b621716061502150
private theorem box30502_12_gram44_checked : box30502_12_gram44.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram44_run (by decide +kernel)

private def box30502_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram43_right.bind (run row30502Orientation.signs 32 0xb7a9a954a5b3b9839753b38282b1b76182615431b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b1828732638187618261b0615431b621b680618085608160b320312095864395b2658073b15381b2b382b1828732547187618261b0515431b621b680856081607160216061507620b32063203120549795864375b265b0658073975381b2b182605275328761b051b621b680856081607160615021505320))).map Grid.toRows)
private def box30502_12_gram45_run0 : Option (Grid 12) := box30502_12_gram45_run0Rows.map Grid.ofRows
private theorem box30502_12_gram45_run0_eq : (box30502_12_gram43_right.bind (run row30502Orientation.signs 32 0xb7a9a954a5b3b9839753b38282b1b76182615431b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b1828732638187618261b0615431b621b680618085608160b320312095864395b2658073b15381b2b382b1828732547187618261b0515431b621b680856081607160216061507620b32063203120549795864375b265b0658073975381b2b182605275328761b051b621b680856081607160615021505320)) = box30502_12_gram45_run0 := by decide +kernel

private def box30502_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram45_run0.bind (run row30502Orientation.signs 32 0xb7a9a954a5b3b9839753b38282b1b76182615431b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b1828732638187618261b0615431b621b680618085608160b320312095864395b2658073b15381b2b382b1828732547187618261b0515431))).map Grid.toRows)
private def box30502_12_gram45_run32 : Option (Grid 12) := box30502_12_gram45_run32Rows.map Grid.ofRows
private theorem box30502_12_gram45_run32_eq : (box30502_12_gram45_run0.bind (run row30502Orientation.signs 32 0xb7a9a954a5b3b9839753b38282b1b76182615431b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b1828732638187618261b0615431b621b680618085608160b320312095864395b2658073b15381b2b382b1828732547187618261b0515431)) = box30502_12_gram45_run32 := by decide +kernel

private def box30502_12_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram45_run32.bind (run row30502Orientation.signs 24 0xb7a9a954a5b3b9839753b38282b1b76182615431b68061808160b320a3b7a5979586318661b5b7954395b765b265b983))).map Grid.toRows)
private def box30502_12_gram45_run64 : Option (Grid 12) := box30502_12_gram45_run64Rows.map Grid.ofRows
private theorem box30502_12_gram45_run64_eq : (box30502_12_gram45_run32.bind (run row30502Orientation.signs 24 0xb7a9a954a5b3b9839753b38282b1b76182615431b68061808160b320a3b7a5979586318661b5b7954395b765b265b983)) = box30502_12_gram45_run64 := by decide +kernel

private theorem box30502_12_gram45_run : box30502_12_gram43_right.bind (run row30502Orientation.signs 88 0xb7a9a954a5b3b9839753b38282b1b76182615431b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b1828732638187618261b0615431b621b680618085608160b320312095864395b2658073b15381b2b382b1828732547187618261b0515431b621b680856081607160216061507620b32063203120549795864375b265b0658073975381b2b182605275328761b051b621b680856081607160615021505320) = box30502_12_gram45_run64 :=
  run_from_eq row30502Orientation.signs 32 56 0xb7a9a954a5b3b9839753b38282b1b76182615431b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b1828732638187618261b0615431b621b680618085608160b320312095864395b2658073b15381b2b382b1828732547187618261b0515431b621b680856081607160216061507620b32063203120549795864375b265b0658073975381b2b182605275328761b051b621b680856081607160615021505320 box30502_12_gram45_run0_eq (run_from_eq row30502Orientation.signs 32 24 0xb7a9a954a5b3b9839753b38282b1b76182615431b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b1828732638187618261b0615431b621b680618085608160b320312095864395b2658073b15381b2b382b1828732547187618261b0515431 box30502_12_gram45_run32_eq (box30502_12_gram45_run64_eq))

def box30502_12_gram45 : Tree 12 := .close 88 0xb7a9a954a5b3b9839753b38282b1b76182615431b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b1828732638187618261b0615431b621b680618085608160b320312095864395b2658073b15381b2b382b1828732547187618261b0515431b621b680856081607160216061507620b32063203120549795864375b265b0658073975381b2b182605275328761b051b621b680856081607160615021505320
private theorem box30502_12_gram45_checked : box30502_12_gram45.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram45_run (by decide +kernel)

def box30502_12_gram43 : Tree 12 := .split 75 0xb265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b6808160b265807381b2b1828761b051b621b680b265807381b2b1828761b051b621b6808160b2658073b1828761b051b621b6808160807381b2b1828761b0518160807381b2b18287618160716061758073876171607620859398328732753270325320 0 5 (199006720202971) box30502_12_gram44 box30502_12_gram45
private theorem box30502_12_gram43_checked : box30502_12_gram43.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram43_run box30502_12_gram43_left_eq box30502_12_gram43_right_eq box30502_12_gram44_checked box30502_12_gram45_checked

def box30502_12_gram39 : Tree 12 := .split 6 0x81b2b1828160216060522150 2 3 (102827631686452) box30502_12_gram40 box30502_12_gram43
private theorem box30502_12_gram39_checked : box30502_12_gram39.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram39_run box30502_12_gram39_left_eq box30502_12_gram39_right_eq box30502_12_gram40_checked box30502_12_gram43_checked

def box30502_12_gram31 : Tree 12 := .split 4 0x8120819398323120 0 5 (189422890477302) box30502_12_gram32 box30502_12_gram39
theorem box30502_12_gram31_checked : box30502_12_gram31.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram31_run box30502_12_gram31_left_eq box30502_12_gram31_right_eq box30502_12_gram32_checked box30502_12_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
