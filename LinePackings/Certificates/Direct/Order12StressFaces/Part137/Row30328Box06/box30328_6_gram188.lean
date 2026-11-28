module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram174_right.bind (run row30328Orientation.signs 2 0xb2512150))).map Grid.toRows)
private def box30328_6_gram188_run0 : Option (Grid 12) := box30328_6_gram188_run0Rows.map Grid.ofRows
private theorem box30328_6_gram188_run0_eq : (box30328_6_gram174_right.bind (run row30328Orientation.signs 2 0xb2512150)) = box30328_6_gram188_run0 := by decide +kernel

private theorem box30328_6_gram188_run : box30328_6_gram174_right.bind (run row30328Orientation.signs 2 0xb2512150) = box30328_6_gram188_run0 :=
  box30328_6_gram188_run0_eq

private def box30328_6_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram188_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram188_left : Option (Grid 12) := box30328_6_gram188_leftRows.map Grid.ofRows
private theorem box30328_6_gram188_left_eq : splitChild? row30328Orientation.signs box30328_6_gram188_run0 0 0 0 7 (87423006527693) false = box30328_6_gram188_left := by decide +kernel

private def box30328_6_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram188_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram188_right : Option (Grid 12) := box30328_6_gram188_rightRows.map Grid.ofRows
private theorem box30328_6_gram188_right_eq : splitChild? row30328Orientation.signs box30328_6_gram188_run0 0 0 0 7 (87423006527693) true = box30328_6_gram188_right := by decide +kernel

private def box30328_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram188_left.bind (run row30328Orientation.signs 1 0x6120))).map Grid.toRows)
private def box30328_6_gram189_run0 : Option (Grid 12) := box30328_6_gram189_run0Rows.map Grid.ofRows
private theorem box30328_6_gram189_run0_eq : (box30328_6_gram188_left.bind (run row30328Orientation.signs 1 0x6120)) = box30328_6_gram189_run0 := by decide +kernel

private theorem box30328_6_gram189_run : box30328_6_gram188_left.bind (run row30328Orientation.signs 1 0x6120) = box30328_6_gram189_run0 :=
  box30328_6_gram189_run0_eq

private def box30328_6_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram189_run0 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram189_left : Option (Grid 12) := box30328_6_gram189_leftRows.map Grid.ofRows
private theorem box30328_6_gram189_left_eq : splitChild? row30328Orientation.signs box30328_6_gram189_run0 0 0 5 7 (-137124678549732) false = box30328_6_gram189_left := by decide +kernel

private def box30328_6_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram189_run0 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram189_right : Option (Grid 12) := box30328_6_gram189_rightRows.map Grid.ofRows
private theorem box30328_6_gram189_right_eq : splitChild? row30328Orientation.signs box30328_6_gram189_run0 0 0 5 7 (-137124678549732) true = box30328_6_gram189_right := by decide +kernel

private def box30328_6_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram189_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_6_gram190_run0 : Option (Grid 12) := box30328_6_gram190_run0Rows.map Grid.ofRows
private theorem box30328_6_gram190_run0_eq : (box30328_6_gram189_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_6_gram190_run0 := by decide +kernel

private theorem box30328_6_gram190_run : box30328_6_gram189_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_6_gram190_run0 :=
  box30328_6_gram190_run0_eq

private def box30328_6_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram190_run0 0 0 0 5 (193315118584269) false).map Grid.toRows)
private def box30328_6_gram190_left : Option (Grid 12) := box30328_6_gram190_leftRows.map Grid.ofRows
private theorem box30328_6_gram190_left_eq : splitChild? row30328Orientation.signs box30328_6_gram190_run0 0 0 0 5 (193315118584269) false = box30328_6_gram190_left := by decide +kernel

private def box30328_6_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram190_run0 0 0 0 5 (193315118584269) true).map Grid.toRows)
private def box30328_6_gram190_right : Option (Grid 12) := box30328_6_gram190_rightRows.map Grid.ofRows
private theorem box30328_6_gram190_right_eq : splitChild? row30328Orientation.signs box30328_6_gram190_run0 0 0 0 5 (193315118584269) true = box30328_6_gram190_right := by decide +kernel

private def box30328_6_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram190_left.bind (run row30328Orientation.signs 32 0x876287327632726172a032a0763061a963b882b6b3a5867387538253a672a372a17291726172a0726072a051a6b0a1b071b082a072a0b3705310321063b8a2b5b1a5867382738073a853875397a2a0726072b052b271b071a051a1b071b072a063703170b3105310a8b792a6a2b5b1a58765a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a1b2b2512150))).map Grid.toRows)
private def box30328_6_gram191_run0 : Option (Grid 12) := box30328_6_gram191_run0Rows.map Grid.ofRows
private theorem box30328_6_gram191_run0_eq : (box30328_6_gram190_left.bind (run row30328Orientation.signs 32 0x876287327632726172a032a0763061a963b882b6b3a5867387538253a672a372a17291726172a0726072a051a6b0a1b071b082a072a0b3705310321063b8a2b5b1a5867382738073a853875397a2a0726072b052b271b071a051a1b071b072a063703170b3105310a8b792a6a2b5b1a58765a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a1b2b2512150)) = box30328_6_gram191_run0 := by decide +kernel

private def box30328_6_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram191_run0.bind (run row30328Orientation.signs 32 0x876287327632726172a032a0763061a963b882b6b3a5867387538253a672a372a17291726172a0726072a051a6b0a1b071b082a072a0b3705310321063b8a2b5b1a5867382738073a853875397a2a0726072b052b271b071a051a1b071b072a063703170b3105310))).map Grid.toRows)
private def box30328_6_gram191_run32 : Option (Grid 12) := box30328_6_gram191_run32Rows.map Grid.ofRows
private theorem box30328_6_gram191_run32_eq : (box30328_6_gram191_run0.bind (run row30328Orientation.signs 32 0x876287327632726172a032a0763061a963b882b6b3a5867387538253a672a372a17291726172a0726072a051a6b0a1b071b082a072a0b3705310321063b8a2b5b1a5867382738073a853875397a2a0726072b052b271b071a051a1b071b072a063703170b3105310)) = box30328_6_gram191_run32 := by decide +kernel

private def box30328_6_gram191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram191_run32.bind (run row30328Orientation.signs 20 0x876287327632726172a032a0763061a963b882b6b3a5867387538253a672a372a17291726172a072))).map Grid.toRows)
private def box30328_6_gram191_run64 : Option (Grid 12) := box30328_6_gram191_run64Rows.map Grid.ofRows
private theorem box30328_6_gram191_run64_eq : (box30328_6_gram191_run32.bind (run row30328Orientation.signs 20 0x876287327632726172a032a0763061a963b882b6b3a5867387538253a672a372a17291726172a072)) = box30328_6_gram191_run64 := by decide +kernel

private theorem box30328_6_gram191_run : box30328_6_gram190_left.bind (run row30328Orientation.signs 84 0x876287327632726172a032a0763061a963b882b6b3a5867387538253a672a372a17291726172a0726072a051a6b0a1b071b082a072a0b3705310321063b8a2b5b1a5867382738073a853875397a2a0726072b052b271b071a051a1b071b072a063703170b3105310a8b792a6a2b5b1a58765a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a1b2b2512150) = box30328_6_gram191_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x876287327632726172a032a0763061a963b882b6b3a5867387538253a672a372a17291726172a0726072a051a6b0a1b071b082a072a0b3705310321063b8a2b5b1a5867382738073a853875397a2a0726072b052b271b071a051a1b071b072a063703170b3105310a8b792a6a2b5b1a58765a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a1b2b2512150 box30328_6_gram191_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x876287327632726172a032a0763061a963b882b6b3a5867387538253a672a372a17291726172a0726072a051a6b0a1b071b082a072a0b3705310321063b8a2b5b1a5867382738073a853875397a2a0726072b052b271b071a051a1b071b072a063703170b3105310 box30328_6_gram191_run32_eq (box30328_6_gram191_run64_eq))

def box30328_6_gram191 : Tree 12 := .close 84 0x876287327632726172a032a0763061a963b882b6b3a5867387538253a672a372a17291726172a0726072a051a6b0a1b071b082a072a0b3705310321063b8a2b5b1a5867382738073a853875397a2a0726072b052b271b071a051a1b071b072a063703170b3105310a8b792a6a2b5b1a58765a1723172a0726072b052b271b071a051327065207120721072b571a56372a1726072b052b27132707120721072b571a5a1b2b2512150
private theorem box30328_6_gram191_checked : box30328_6_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram190_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram191_run (by decide +kernel)

private def box30328_6_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram190_right.bind (run row30328Orientation.signs 32 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5a0b5b3a5b1a5b0a587658673317260727152b0527251a051ba21a1b0b2a0637032706520b310531063b8b37672b5a0b5b0a5867587656572317260727152b0527251a051a1b0b2a063703270652072b5a0b571a5b0a56372a17260727152b0527251a051ba21a1b0b2a032707120721072b5a0b571a5b0a5a152b052b2512150))).map Grid.toRows)
private def box30328_6_gram192_run0 : Option (Grid 12) := box30328_6_gram192_run0Rows.map Grid.ofRows
private theorem box30328_6_gram192_run0_eq : (box30328_6_gram190_right.bind (run row30328Orientation.signs 32 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5a0b5b3a5b1a5b0a587658673317260727152b0527251a051ba21a1b0b2a0637032706520b310531063b8b37672b5a0b5b0a5867587656572317260727152b0527251a051a1b0b2a063703270652072b5a0b571a5b0a56372a17260727152b0527251a051ba21a1b0b2a032707120721072b5a0b571a5b0a5a152b052b2512150)) = box30328_6_gram192_run0 := by decide +kernel

private def box30328_6_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram192_run0.bind (run row30328Orientation.signs 32 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5a0b5b3a5b1a5b0a587658673317260727152b0527251a051ba21a1b0b2a0637032706520b310531063b8b37672b5a0b5b0a5867587656572317260727152b052))).map Grid.toRows)
private def box30328_6_gram192_run32 : Option (Grid 12) := box30328_6_gram192_run32Rows.map Grid.ofRows
private theorem box30328_6_gram192_run32_eq : (box30328_6_gram192_run0.bind (run row30328Orientation.signs 32 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5a0b5b3a5b1a5b0a587658673317260727152b0527251a051ba21a1b0b2a0637032706520b310531063b8b37672b5a0b5b0a5867587656572317260727152b052)) = box30328_6_gram192_run32 := by decide +kernel

private def box30328_6_gram192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram192_run32.bind (run row30328Orientation.signs 32 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5))).map Grid.toRows)
private def box30328_6_gram192_run64 : Option (Grid 12) := box30328_6_gram192_run64Rows.map Grid.ofRows
private theorem box30328_6_gram192_run64_eq : (box30328_6_gram192_run32.bind (run row30328Orientation.signs 32 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5)) = box30328_6_gram192_run64 := by decide +kernel

private def box30328_6_gram192_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram192_run64.bind (run row30328Orientation.signs 8 0xb17676858675876363708730652063b8))).map Grid.toRows)
private def box30328_6_gram192_run96 : Option (Grid 12) := box30328_6_gram192_run96Rows.map Grid.ofRows
private theorem box30328_6_gram192_run96_eq : (box30328_6_gram192_run64.bind (run row30328Orientation.signs 8 0xb17676858675876363708730652063b8)) = box30328_6_gram192_run96 := by decide +kernel

private theorem box30328_6_gram192_run : box30328_6_gram190_right.bind (run row30328Orientation.signs 104 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5a0b5b3a5b1a5b0a587658673317260727152b0527251a051ba21a1b0b2a0637032706520b310531063b8b37672b5a0b5b0a5867587656572317260727152b0527251a051a1b0b2a063703270652072b5a0b571a5b0a56372a17260727152b0527251a051ba21a1b0b2a032707120721072b5a0b571a5b0a5a152b052b2512150) = box30328_6_gram192_run96 :=
  run_from_eq row30328Orientation.signs 32 72 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5a0b5b3a5b1a5b0a587658673317260727152b0527251a051ba21a1b0b2a0637032706520b310531063b8b37672b5a0b5b0a5867587656572317260727152b0527251a051a1b0b2a063703270652072b5a0b571a5b0a56372a17260727152b0527251a051ba21a1b0b2a032707120721072b5a0b571a5b0a5a152b052b2512150 box30328_6_gram192_run0_eq (run_from_eq row30328Orientation.signs 32 40 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5a0b5b3a5b1a5b0a587658673317260727152b0527251a051ba21a1b0b2a0637032706520b310531063b8b37672b5a0b5b0a5867587656572317260727152b052 box30328_6_gram192_run32_eq (run_from_eq row30328Orientation.signs 32 8 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5 box30328_6_gram192_run64_eq (box30328_6_gram192_run96_eq)))

def box30328_6_gram192 : Tree 12 := .close 104 0xb17676858675876363708730652063b860738653805263b882b6b3a5865382a063706520b310531063b8a8b782b6b3a586738073a853617231726072b052725161b0b2a063703270b310531063b8a2b5a0b5b3a5b1a5b0a587658673317260727152b0527251a051ba21a1b0b2a0637032706520b310531063b8b37672b5a0b5b0a5867587656572317260727152b0527251a051a1b0b2a063703270652072b5a0b571a5b0a56372a17260727152b0527251a051ba21a1b0b2a032707120721072b5a0b571a5b0a5a152b052b2512150
private theorem box30328_6_gram192_checked : box30328_6_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram190_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram192_run (by decide +kernel)

def box30328_6_gram190 : Tree 12 := .split 1 0xba75 0 5 (193315118584269) box30328_6_gram191 box30328_6_gram192
private theorem box30328_6_gram190_checked : box30328_6_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram189_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram190_run box30328_6_gram190_left_eq box30328_6_gram190_right_eq box30328_6_gram191_checked box30328_6_gram192_checked

private def box30328_6_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram189_right.bind (run row30328Orientation.signs 9 0x71303120327072a065b7b3a772b5a0b5ba75))).map Grid.toRows)
private def box30328_6_gram193_run0 : Option (Grid 12) := box30328_6_gram193_run0Rows.map Grid.ofRows
private theorem box30328_6_gram193_run0_eq : (box30328_6_gram189_right.bind (run row30328Orientation.signs 9 0x71303120327072a065b7b3a772b5a0b5ba75)) = box30328_6_gram193_run0 := by decide +kernel

private theorem box30328_6_gram193_run : box30328_6_gram189_right.bind (run row30328Orientation.signs 9 0x71303120327072a065b7b3a772b5a0b5ba75) = box30328_6_gram193_run0 :=
  box30328_6_gram193_run0_eq

private def box30328_6_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram193_run0 0 0 0 5 (193315118584269) false).map Grid.toRows)
private def box30328_6_gram193_left : Option (Grid 12) := box30328_6_gram193_leftRows.map Grid.ofRows
private theorem box30328_6_gram193_left_eq : splitChild? row30328Orientation.signs box30328_6_gram193_run0 0 0 0 5 (193315118584269) false = box30328_6_gram193_left := by decide +kernel

private def box30328_6_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram193_run0 0 0 0 5 (193315118584269) true).map Grid.toRows)
private def box30328_6_gram193_right : Option (Grid 12) := box30328_6_gram193_rightRows.map Grid.ofRows
private theorem box30328_6_gram193_right_eq : splitChild? row30328Orientation.signs box30328_6_gram193_run0 0 0 0 5 (193315118584269) true = box30328_6_gram193_right := by decide +kernel

private def box30328_6_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram193_left.bind (run row30328Orientation.signs 32 0x765353828532653282a05310321063b8a8b782b680b68765807386536572a072637031707120b3105310721063b8a2b572b5b1a571a586758765b3a26572a3726372a17231726072b052b271a051327065207120721072b571a5a1526052b2512150))).map Grid.toRows)
private def box30328_6_gram194_run0 : Option (Grid 12) := box30328_6_gram194_run0Rows.map Grid.ofRows
private theorem box30328_6_gram194_run0_eq : (box30328_6_gram193_left.bind (run row30328Orientation.signs 32 0x765353828532653282a05310321063b8a8b782b680b68765807386536572a072637031707120b3105310721063b8a2b572b5b1a571a586758765b3a26572a3726372a17231726072b052b271a051327065207120721072b571a5a1526052b2512150)) = box30328_6_gram194_run0 := by decide +kernel

private def box30328_6_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram194_run0.bind (run row30328Orientation.signs 17 0x765353828532653282a05310321063b8a8b782b680b68765807386536572a0726370))).map Grid.toRows)
private def box30328_6_gram194_run32 : Option (Grid 12) := box30328_6_gram194_run32Rows.map Grid.ofRows
private theorem box30328_6_gram194_run32_eq : (box30328_6_gram194_run0.bind (run row30328Orientation.signs 17 0x765353828532653282a05310321063b8a8b782b680b68765807386536572a0726370)) = box30328_6_gram194_run32 := by decide +kernel

private theorem box30328_6_gram194_run : box30328_6_gram193_left.bind (run row30328Orientation.signs 49 0x765353828532653282a05310321063b8a8b782b680b68765807386536572a072637031707120b3105310721063b8a2b572b5b1a571a586758765b3a26572a3726372a17231726072b052b271a051327065207120721072b571a5a1526052b2512150) = box30328_6_gram194_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x765353828532653282a05310321063b8a8b782b680b68765807386536572a072637031707120b3105310721063b8a2b572b5b1a571a586758765b3a26572a3726372a17231726072b052b271a051327065207120721072b571a5a1526052b2512150 box30328_6_gram194_run0_eq (box30328_6_gram194_run32_eq)

def box30328_6_gram194 : Tree 12 := .close 49 0x765353828532653282a05310321063b8a8b782b680b68765807386536572a072637031707120b3105310721063b8a2b572b5b1a571a586758765b3a26572a3726372a17231726072b052b271a051327065207120721072b571a5a1526052b2512150
private theorem box30328_6_gram194_checked : box30328_6_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram193_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram194_run (by decide +kernel)

private def box30328_6_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram193_right.bind (run row30328Orientation.signs 32 0x819498729172817287328730321082b680b682738073865397a2637031706520531063b892a6b376a2b586758765a67231726072b052b271b0716370327065207120721072b5b1a571a56372a1726072b052b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_6_gram195_run0 : Option (Grid 12) := box30328_6_gram195_run0Rows.map Grid.ofRows
private theorem box30328_6_gram195_run0_eq : (box30328_6_gram193_right.bind (run row30328Orientation.signs 32 0x819498729172817287328730321082b680b682738073865397a2637031706520531063b892a6b376a2b586758765a67231726072b052b271b0716370327065207120721072b5b1a571a56372a1726072b052b27132707120721072b571a5a152b2512150)) = box30328_6_gram195_run0 := by decide +kernel

private def box30328_6_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram195_run0.bind (run row30328Orientation.signs 18 0x819498729172817287328730321082b680b682738073865397a2637031706520531063b8))).map Grid.toRows)
private def box30328_6_gram195_run32 : Option (Grid 12) := box30328_6_gram195_run32Rows.map Grid.ofRows
private theorem box30328_6_gram195_run32_eq : (box30328_6_gram195_run0.bind (run row30328Orientation.signs 18 0x819498729172817287328730321082b680b682738073865397a2637031706520531063b8)) = box30328_6_gram195_run32 := by decide +kernel

private theorem box30328_6_gram195_run : box30328_6_gram193_right.bind (run row30328Orientation.signs 50 0x819498729172817287328730321082b680b682738073865397a2637031706520531063b892a6b376a2b586758765a67231726072b052b271b0716370327065207120721072b5b1a571a56372a1726072b052b27132707120721072b571a5a152b2512150) = box30328_6_gram195_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x819498729172817287328730321082b680b682738073865397a2637031706520531063b892a6b376a2b586758765a67231726072b052b271b0716370327065207120721072b5b1a571a56372a1726072b052b27132707120721072b571a5a152b2512150 box30328_6_gram195_run0_eq (box30328_6_gram195_run32_eq)

def box30328_6_gram195 : Tree 12 := .close 50 0x819498729172817287328730321082b680b682738073865397a2637031706520531063b892a6b376a2b586758765a67231726072b052b271b0716370327065207120721072b5b1a571a56372a1726072b052b27132707120721072b571a5a152b2512150
private theorem box30328_6_gram195_checked : box30328_6_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram193_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram195_run (by decide +kernel)

def box30328_6_gram193 : Tree 12 := .split 9 0x71303120327072a065b7b3a772b5a0b5ba75 0 5 (193315118584269) box30328_6_gram194 box30328_6_gram195
private theorem box30328_6_gram193_checked : box30328_6_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram189_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram193_run box30328_6_gram193_left_eq box30328_6_gram193_right_eq box30328_6_gram194_checked box30328_6_gram195_checked

def box30328_6_gram189 : Tree 12 := .split 1 0x6120 5 7 (-137124678549732) box30328_6_gram190 box30328_6_gram193
private theorem box30328_6_gram189_checked : box30328_6_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram188_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram189_run box30328_6_gram189_left_eq box30328_6_gram189_right_eq box30328_6_gram190_checked box30328_6_gram193_checked

private def box30328_6_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram188_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_6_gram196_run0 : Option (Grid 12) := box30328_6_gram196_run0Rows.map Grid.ofRows
private theorem box30328_6_gram196_run0_eq : (box30328_6_gram188_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_6_gram196_run0 := by decide +kernel

private theorem box30328_6_gram196_run : box30328_6_gram188_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_6_gram196_run0 :=
  box30328_6_gram196_run0_eq

private def box30328_6_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram196_run0 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram196_left : Option (Grid 12) := box30328_6_gram196_leftRows.map Grid.ofRows
private theorem box30328_6_gram196_left_eq : splitChild? row30328Orientation.signs box30328_6_gram196_run0 0 0 5 7 (-137124678549732) false = box30328_6_gram196_left := by decide +kernel

private def box30328_6_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram196_run0 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram196_right : Option (Grid 12) := box30328_6_gram196_rightRows.map Grid.ofRows
private theorem box30328_6_gram196_right_eq : splitChild? row30328Orientation.signs box30328_6_gram196_run0 0 0 5 7 (-137124678549732) true = box30328_6_gram196_right := by decide +kernel

private def box30328_6_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram196_left.bind (run row30328Orientation.signs 28 0x713031723270713072b571a563723172a1b0b2a032708230a8b772b5a0b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_6_gram197_run0 : Option (Grid 12) := box30328_6_gram197_run0Rows.map Grid.ofRows
private theorem box30328_6_gram197_run0_eq : (box30328_6_gram196_left.bind (run row30328Orientation.signs 28 0x713031723270713072b571a563723172a1b0b2a032708230a8b772b5a0b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075)) = box30328_6_gram197_run0 := by decide +kernel

private theorem box30328_6_gram197_run : box30328_6_gram196_left.bind (run row30328Orientation.signs 28 0x713031723270713072b571a563723172a1b0b2a032708230a8b772b5a0b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075) = box30328_6_gram197_run0 :=
  box30328_6_gram197_run0_eq

private def box30328_6_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram197_run0 0 0 0 5 (193315118584269) false).map Grid.toRows)
private def box30328_6_gram197_left : Option (Grid 12) := box30328_6_gram197_leftRows.map Grid.ofRows
private theorem box30328_6_gram197_left_eq : splitChild? row30328Orientation.signs box30328_6_gram197_run0 0 0 0 5 (193315118584269) false = box30328_6_gram197_left := by decide +kernel

private def box30328_6_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram197_run0 0 0 0 5 (193315118584269) true).map Grid.toRows)
private def box30328_6_gram197_right : Option (Grid 12) := box30328_6_gram197_rightRows.map Grid.ofRows
private theorem box30328_6_gram197_right_eq : splitChild? row30328Orientation.signs box30328_6_gram197_run0 0 0 0 5 (193315118584269) true = box30328_6_gram197_right := by decide +kernel

private def box30328_6_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram197_left.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263b882b6b3a586738753825363705310321063b86072725182a08670317071306520b310a85331726072b05272513270725021505310))).map Grid.toRows)
private def box30328_6_gram198_run0 : Option (Grid 12) := box30328_6_gram198_run0Rows.map Grid.ofRows
private theorem box30328_6_gram198_run0_eq : (box30328_6_gram197_left.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263b882b6b3a586738753825363705310321063b86072725182a08670317071306520b310a85331726072b05272513270725021505310)) = box30328_6_gram198_run0 := by decide +kernel

private def box30328_6_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram198_run0.bind (run row30328Orientation.signs 2 0x20656583))).map Grid.toRows)
private def box30328_6_gram198_run32 : Option (Grid 12) := box30328_6_gram198_run32Rows.map Grid.ofRows
private theorem box30328_6_gram198_run32_eq : (box30328_6_gram198_run0.bind (run row30328Orientation.signs 2 0x20656583)) = box30328_6_gram198_run32 := by decide +kernel

private theorem box30328_6_gram198_run : box30328_6_gram197_left.bind (run row30328Orientation.signs 34 0x206565836073865353828532653263b882b6b3a586738753825363705310321063b86072725182a08670317071306520b310a85331726072b05272513270725021505310) = box30328_6_gram198_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x206565836073865353828532653263b882b6b3a586738753825363705310321063b86072725182a08670317071306520b310a85331726072b05272513270725021505310 box30328_6_gram198_run0_eq (box30328_6_gram198_run32_eq)

def box30328_6_gram198 : Tree 12 := .close 34 0x206565836073865353828532653263b882b6b3a586738753825363705310321063b86072725182a08670317071306520b310a85331726072b05272513270725021505310
private theorem box30328_6_gram198_checked : box30328_6_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram197_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram198_run (by decide +kernel)

private def box30328_6_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram197_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram199_run0 : Option (Grid 12) := box30328_6_gram199_run0Rows.map Grid.ofRows
private theorem box30328_6_gram199_run0_eq : (box30328_6_gram197_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram199_run0 := by decide +kernel

private theorem box30328_6_gram199_run : box30328_6_gram197_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram199_run0 :=
  box30328_6_gram199_run0_eq

def box30328_6_gram199 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram199_checked : box30328_6_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram197_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram199_run (by decide +kernel)

def box30328_6_gram197 : Tree 12 := .split 28 0x713031723270713072b571a563723172a1b0b2a032708230a8b772b5a0b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075 0 5 (193315118584269) box30328_6_gram198 box30328_6_gram199
private theorem box30328_6_gram197_checked : box30328_6_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram196_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram197_run box30328_6_gram197_left_eq box30328_6_gram197_right_eq box30328_6_gram198_checked box30328_6_gram199_checked

private def box30328_6_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram196_right.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5a1723172b052b2a072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5b052a1b0b2a072a0327072b5a0b5b0a56372b052b2a072a0327072b5a0b5b0a5807372a065b7b3a7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_6_gram200_run0 : Option (Grid 12) := box30328_6_gram200_run0Rows.map Grid.ofRows
private theorem box30328_6_gram200_run0_eq : (box30328_6_gram196_right.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5a1723172b052b2a072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5b052a1b0b2a072a0327072b5a0b5b0a56372b052b2a072a0327072b5a0b5b0a5807372a065b7b3a7b0a7a0b5ba75)) = box30328_6_gram200_run0 := by decide +kernel

private def box30328_6_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram200_run0.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5a1723172b052b2a072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5a172b052))).map Grid.toRows)
private def box30328_6_gram200_run32 : Option (Grid 12) := box30328_6_gram200_run32Rows.map Grid.ofRows
private theorem box30328_6_gram200_run32_eq : (box30328_6_gram200_run0.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5a1723172b052b2a072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5a172b052)) = box30328_6_gram200_run32 := by decide +kernel

private def box30328_6_gram200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram200_run32.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5))).map Grid.toRows)
private def box30328_6_gram200_run64 : Option (Grid 12) := box30328_6_gram200_run64Rows.map Grid.ofRows
private theorem box30328_6_gram200_run64_eq : (box30328_6_gram200_run32.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5)) = box30328_6_gram200_run64 := by decide +kernel

private def box30328_6_gram200_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram200_run64.bind (run row30328Orientation.signs 12 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172))).map Grid.toRows)
private def box30328_6_gram200_run96 : Option (Grid 12) := box30328_6_gram200_run96Rows.map Grid.ofRows
private theorem box30328_6_gram200_run96_eq : (box30328_6_gram200_run64.bind (run row30328Orientation.signs 12 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172)) = box30328_6_gram200_run96 := by decide +kernel

private theorem box30328_6_gram200_run : box30328_6_gram196_right.bind (run row30328Orientation.signs 108 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5a1723172b052b2a072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5b052a1b0b2a072a0327072b5a0b5b0a56372b052b2a072a0327072b5a0b5b0a5807372a065b7b3a7b0a7a0b5ba75) = box30328_6_gram200_run96 :=
  run_from_eq row30328Orientation.signs 32 76 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5a1723172b052b2a072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5b052a1b0b2a072a0327072b5a0b5b0a56372b052b2a072a0327072b5a0b5b0a5807372a065b7b3a7b0a7a0b5ba75 box30328_6_gram200_run0_eq (run_from_eq row30328Orientation.signs 32 44 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5a1723172b052b2a072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5a172b052 box30328_6_gram200_run32_eq (run_from_eq row30328Orientation.signs 32 12 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5 box30328_6_gram200_run64_eq (box30328_6_gram200_run96_eq)))

private def box30328_6_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram200_run96 0 0 0 5 (193315118584269) false).map Grid.toRows)
private def box30328_6_gram200_left : Option (Grid 12) := box30328_6_gram200_leftRows.map Grid.ofRows
private theorem box30328_6_gram200_left_eq : splitChild? row30328Orientation.signs box30328_6_gram200_run96 0 0 0 5 (193315118584269) false = box30328_6_gram200_left := by decide +kernel

private def box30328_6_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram200_run96 0 0 0 5 (193315118584269) true).map Grid.toRows)
private def box30328_6_gram200_right : Option (Grid 12) := box30328_6_gram200_rightRows.map Grid.ofRows
private theorem box30328_6_gram200_right_eq : splitChild? row30328Orientation.signs box30328_6_gram200_run96 0 0 0 5 (193315118584269) true = box30328_6_gram200_right := by decide +kernel

private def box30328_6_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram200_left.bind (run row30328Orientation.signs 32 0x63203276638560737263637065205310321063b86073865331706520b310531063b886733172607263703270b310721063b872b5b1a571a5b0a58675a175876531726072b052b2a072a0327071306520b310a2b572b5a0b5b1a571a5b0a5a17231726072b052b2a072a032707130a2b572b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a53172a152b052b2a072a032702150))).map Grid.toRows)
private def box30328_6_gram201_run0 : Option (Grid 12) := box30328_6_gram201_run0Rows.map Grid.ofRows
private theorem box30328_6_gram201_run0_eq : (box30328_6_gram200_left.bind (run row30328Orientation.signs 32 0x63203276638560737263637065205310321063b86073865331706520b310531063b886733172607263703270b310721063b872b5b1a571a5b0a58675a175876531726072b052b2a072a0327071306520b310a2b572b5a0b5b1a571a5b0a5a17231726072b052b2a072a032707130a2b572b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a53172a152b052b2a072a032702150)) = box30328_6_gram201_run0 := by decide +kernel

private def box30328_6_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram201_run0.bind (run row30328Orientation.signs 32 0x63203276638560737263637065205310321063b86073865331706520b310531063b886733172607263703270b310721063b872b5b1a571a5b0a58675a175876531726072b052b2a072a0327071306520b310a2b572b5a0b5b1a571a5))).map Grid.toRows)
private def box30328_6_gram201_run32 : Option (Grid 12) := box30328_6_gram201_run32Rows.map Grid.ofRows
private theorem box30328_6_gram201_run32_eq : (box30328_6_gram201_run0.bind (run row30328Orientation.signs 32 0x63203276638560737263637065205310321063b86073865331706520b310531063b886733172607263703270b310721063b872b5b1a571a5b0a58675a175876531726072b052b2a072a0327071306520b310a2b572b5a0b5b1a571a5)) = box30328_6_gram201_run32 := by decide +kernel

private def box30328_6_gram201_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram201_run32.bind (run row30328Orientation.signs 14 0x63203276638560737263637065205310321063b86073865331706520))).map Grid.toRows)
private def box30328_6_gram201_run64 : Option (Grid 12) := box30328_6_gram201_run64Rows.map Grid.ofRows
private theorem box30328_6_gram201_run64_eq : (box30328_6_gram201_run32.bind (run row30328Orientation.signs 14 0x63203276638560737263637065205310321063b86073865331706520)) = box30328_6_gram201_run64 := by decide +kernel

private theorem box30328_6_gram201_run : box30328_6_gram200_left.bind (run row30328Orientation.signs 78 0x63203276638560737263637065205310321063b86073865331706520b310531063b886733172607263703270b310721063b872b5b1a571a5b0a58675a175876531726072b052b2a072a0327071306520b310a2b572b5a0b5b1a571a5b0a5a17231726072b052b2a072a032707130a2b572b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a53172a152b052b2a072a032702150) = box30328_6_gram201_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x63203276638560737263637065205310321063b86073865331706520b310531063b886733172607263703270b310721063b872b5b1a571a5b0a58675a175876531726072b052b2a072a0327071306520b310a2b572b5a0b5b1a571a5b0a5a17231726072b052b2a072a032707130a2b572b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a53172a152b052b2a072a032702150 box30328_6_gram201_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x63203276638560737263637065205310321063b86073865331706520b310531063b886733172607263703270b310721063b872b5b1a571a5b0a58675a175876531726072b052b2a072a0327071306520b310a2b572b5a0b5b1a571a5 box30328_6_gram201_run32_eq (box30328_6_gram201_run64_eq))

def box30328_6_gram201 : Tree 12 := .close 78 0x63203276638560737263637065205310321063b86073865331706520b310531063b886733172607263703270b310721063b872b5b1a571a5b0a58675a175876531726072b052b2a072a0327071306520b310a2b572b5a0b5b1a571a5b0a5a17231726072b052b2a072a032707130a2b572b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a53172a152b052b2a072a032702150
private theorem box30328_6_gram201_checked : box30328_6_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram200_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram201_run (by decide +kernel)

private def box30328_6_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram200_right.bind (run row30328Orientation.signs 32 0x307676856385867560737063605287306520531063b865878675807360736072805287b082a072a063703170873071306520b31063b882b6b376a2b5b1a571a586738073a853a17231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072b052b2a072a063708230713065203120531063b8a8b7a3b7b37672b5a0b571a5b0a58675876531726072a152b052b25121506520))).map Grid.toRows)
private def box30328_6_gram202_run0 : Option (Grid 12) := box30328_6_gram202_run0Rows.map Grid.ofRows
private theorem box30328_6_gram202_run0_eq : (box30328_6_gram200_right.bind (run row30328Orientation.signs 32 0x307676856385867560737063605287306520531063b865878675807360736072805287b082a072a063703170873071306520b31063b882b6b376a2b5b1a571a586738073a853a17231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072b052b2a072a063708230713065203120531063b8a8b7a3b7b37672b5a0b571a5b0a58675876531726072a152b052b25121506520)) = box30328_6_gram202_run0 := by decide +kernel

private def box30328_6_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram202_run0.bind (run row30328Orientation.signs 32 0x307676856385867560737063605287306520531063b865878675807360736072805287b082a072a063703170873071306520b31063b882b6b376a2b5b1a571a586738073a853a17231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a58765))).map Grid.toRows)
private def box30328_6_gram202_run32 : Option (Grid 12) := box30328_6_gram202_run32Rows.map Grid.ofRows
private theorem box30328_6_gram202_run32_eq : (box30328_6_gram202_run0.bind (run row30328Orientation.signs 32 0x307676856385867560737063605287306520531063b865878675807360736072805287b082a072a063703170873071306520b31063b882b6b376a2b5b1a571a586738073a853a17231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a58765)) = box30328_6_gram202_run32 := by decide +kernel

private def box30328_6_gram202_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram202_run32.bind (run row30328Orientation.signs 24 0x307676856385867560737063605287306520531063b865878675807360736072805287b082a072a06370317087307130))).map Grid.toRows)
private def box30328_6_gram202_run64 : Option (Grid 12) := box30328_6_gram202_run64Rows.map Grid.ofRows
private theorem box30328_6_gram202_run64_eq : (box30328_6_gram202_run32.bind (run row30328Orientation.signs 24 0x307676856385867560737063605287306520531063b865878675807360736072805287b082a072a06370317087307130)) = box30328_6_gram202_run64 := by decide +kernel

private theorem box30328_6_gram202_run : box30328_6_gram200_right.bind (run row30328Orientation.signs 88 0x307676856385867560737063605287306520531063b865878675807360736072805287b082a072a063703170873071306520b31063b882b6b376a2b5b1a571a586738073a853a17231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072b052b2a072a063708230713065203120531063b8a8b7a3b7b37672b5a0b571a5b0a58675876531726072a152b052b25121506520) = box30328_6_gram202_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x307676856385867560737063605287306520531063b865878675807360736072805287b082a072a063703170873071306520b31063b882b6b376a2b5b1a571a586738073a853a17231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072b052b2a072a063708230713065203120531063b8a8b7a3b7b37672b5a0b571a5b0a58675876531726072a152b052b25121506520 box30328_6_gram202_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x307676856385867560737063605287306520531063b865878675807360736072805287b082a072a063703170873071306520b31063b882b6b376a2b5b1a571a586738073a853a17231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a58765 box30328_6_gram202_run32_eq (box30328_6_gram202_run64_eq))

def box30328_6_gram202 : Tree 12 := .close 88 0x307676856385867560737063605287306520531063b865878675807360736072805287b082a072a063703170873071306520b31063b882b6b376a2b5b1a571a586738073a853a17231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072b052b2a072a063708230713065203120531063b8a8b7a3b7b37672b5a0b571a5b0a58675876531726072a152b052b25121506520
private theorem box30328_6_gram202_checked : box30328_6_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram200_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram202_run (by decide +kernel)

def box30328_6_gram200 : Tree 12 := .split 108 0x63b8b37672b5a0b571a5b0a5a172b052b2a0713063b83172b052b2a072a032707130b37672b5a0b571a5b0a58675a1723172b052b2a07130652072b5a0b571a5a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5a1723172b052b2a072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5a172b052b2a072a032707130312072b5a0b571a5b0a5b052a1b0b2a072a0327072b5a0b5b0a56372b052b2a072a0327072b5a0b5b0a5807372a065b7b3a7b0a7a0b5ba75 0 5 (193315118584269) box30328_6_gram201 box30328_6_gram202
private theorem box30328_6_gram200_checked : box30328_6_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram196_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram200_run box30328_6_gram200_left_eq box30328_6_gram200_right_eq box30328_6_gram201_checked box30328_6_gram202_checked

def box30328_6_gram196 : Tree 12 := .split 1 0xa073 5 7 (-137124678549732) box30328_6_gram197 box30328_6_gram200
private theorem box30328_6_gram196_checked : box30328_6_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram188_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram196_run box30328_6_gram196_left_eq box30328_6_gram196_right_eq box30328_6_gram197_checked box30328_6_gram200_checked

def box30328_6_gram188 : Tree 12 := .split 2 0xb2512150 0 7 (87423006527693) box30328_6_gram189 box30328_6_gram196
theorem box30328_6_gram188_checked : box30328_6_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram174_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram188_run box30328_6_gram188_left_eq box30328_6_gram188_right_eq box30328_6_gram189_checked box30328_6_gram196_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
