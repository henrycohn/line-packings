module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.Bounds

/-! # Gram checks for row 27696 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27696_10_gram42_run : box27696_10_gram4_right.bind (run row27696Orientation.signs 0 0x0) = box27696_10_gram4_right :=
  run_from_zero row27696Orientation.signs 0 box27696_10_gram4_right

private def box27696_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram4_right 0 0 7 11 (-68218519866506) false).map Grid.toRows)
private def box27696_10_gram42_left : Option (Grid 12) := box27696_10_gram42_leftRows.map Grid.ofRows
private theorem box27696_10_gram42_left_eq : splitChild? row27696Orientation.signs box27696_10_gram4_right 0 0 7 11 (-68218519866506) false = box27696_10_gram42_left := by decide +kernel

private def box27696_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram4_right 0 0 7 11 (-68218519866506) true).map Grid.toRows)
private def box27696_10_gram42_right : Option (Grid 12) := box27696_10_gram42_rightRows.map Grid.ofRows
private theorem box27696_10_gram42_right_eq : splitChild? row27696Orientation.signs box27696_10_gram4_right 0 0 7 11 (-68218519866506) true = box27696_10_gram42_right := by decide +kernel

private def box27696_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram42_left.bind (run row27696Orientation.signs 4 0xb36585baa8b7b576))).map Grid.toRows)
private def box27696_10_gram43_run0 : Option (Grid 12) := box27696_10_gram43_run0Rows.map Grid.ofRows
private theorem box27696_10_gram43_run0_eq : (box27696_10_gram42_left.bind (run row27696Orientation.signs 4 0xb36585baa8b7b576)) = box27696_10_gram43_run0 := by decide +kernel

private theorem box27696_10_gram43_run : box27696_10_gram42_left.bind (run row27696Orientation.signs 4 0xb36585baa8b7b576) = box27696_10_gram43_run0 :=
  box27696_10_gram43_run0_eq

private def box27696_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram43_run0 0 0 6 7 (129557202782035) false).map Grid.toRows)
private def box27696_10_gram43_left : Option (Grid 12) := box27696_10_gram43_leftRows.map Grid.ofRows
private theorem box27696_10_gram43_left_eq : splitChild? row27696Orientation.signs box27696_10_gram43_run0 0 0 6 7 (129557202782035) false = box27696_10_gram43_left := by decide +kernel

private def box27696_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram43_run0 0 0 6 7 (129557202782035) true).map Grid.toRows)
private def box27696_10_gram43_right : Option (Grid 12) := box27696_10_gram43_rightRows.map Grid.ofRows
private theorem box27696_10_gram43_right_eq : splitChild? row27696Orientation.signs box27696_10_gram43_run0 0 0 6 7 (129557202782035) true = box27696_10_gram43_right := by decide +kernel

private def box27696_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram43_left.bind (run row27696Orientation.signs 11 0x32102130321021303210213032103276738575ba8576))).map Grid.toRows)
private def box27696_10_gram44_run0 : Option (Grid 12) := box27696_10_gram44_run0Rows.map Grid.ofRows
private theorem box27696_10_gram44_run0_eq : (box27696_10_gram43_left.bind (run row27696Orientation.signs 11 0x32102130321021303210213032103276738575ba8576)) = box27696_10_gram44_run0 := by decide +kernel

private theorem box27696_10_gram44_run : box27696_10_gram43_left.bind (run row27696Orientation.signs 11 0x32102130321021303210213032103276738575ba8576) = box27696_10_gram44_run0 :=
  box27696_10_gram44_run0_eq

private def box27696_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram44_run0 0 0 7 11 (-89579794597210) false).map Grid.toRows)
private def box27696_10_gram44_left : Option (Grid 12) := box27696_10_gram44_leftRows.map Grid.ofRows
private theorem box27696_10_gram44_left_eq : splitChild? row27696Orientation.signs box27696_10_gram44_run0 0 0 7 11 (-89579794597210) false = box27696_10_gram44_left := by decide +kernel

private def box27696_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram44_run0 0 0 7 11 (-89579794597210) true).map Grid.toRows)
private def box27696_10_gram44_right : Option (Grid 12) := box27696_10_gram44_rightRows.map Grid.ofRows
private theorem box27696_10_gram44_right_eq : splitChild? row27696Orientation.signs box27696_10_gram44_run0 0 0 7 11 (-89579794597210) true = box27696_10_gram44_right := by decide +kernel

private def box27696_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram44_left.bind (run row27696Orientation.signs 32 0x109590759174907497549173507397537162706254715371735160312130321063b932b9b3a76187a38671869276975371627351b3212130321063b932a9a3b8b3a7a2879276b1766184975371627351b3212130321032a982b784a7a287b176b184618471628261213032a9a4b784a7a3869276a695a395a475618475baa3b8a8b7a6b7a4b764b754b782b797b695b6b576))).map Grid.toRows)
private def box27696_10_gram45_run0 : Option (Grid 12) := box27696_10_gram45_run0Rows.map Grid.ofRows
private theorem box27696_10_gram45_run0_eq : (box27696_10_gram44_left.bind (run row27696Orientation.signs 32 0x109590759174907497549173507397537162706254715371735160312130321063b932b9b3a76187a38671869276975371627351b3212130321063b932a9a3b8b3a7a2879276b1766184975371627351b3212130321032a982b784a7a287b176b184618471628261213032a9a4b784a7a3869276a695a395a475618475baa3b8a8b7a6b7a4b764b754b782b797b695b6b576)) = box27696_10_gram45_run0 := by decide +kernel

private def box27696_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram45_run0.bind (run row27696Orientation.signs 32 0x109590759174907497549173507397537162706254715371735160312130321063b932b9b3a76187a38671869276975371627351b3212130321063b932a9a3b8b3a7a2879276b1766184975371627351b321))).map Grid.toRows)
private def box27696_10_gram45_run32 : Option (Grid 12) := box27696_10_gram45_run32Rows.map Grid.ofRows
private theorem box27696_10_gram45_run32_eq : (box27696_10_gram45_run0.bind (run row27696Orientation.signs 32 0x109590759174907497549173507397537162706254715371735160312130321063b932b9b3a76187a38671869276975371627351b3212130321063b932a9a3b8b3a7a2879276b1766184975371627351b321)) = box27696_10_gram45_run32 := by decide +kernel

private def box27696_10_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram45_run32.bind (run row27696Orientation.signs 9 0x109590759174907497549173507397537162))).map Grid.toRows)
private def box27696_10_gram45_run64 : Option (Grid 12) := box27696_10_gram45_run64Rows.map Grid.ofRows
private theorem box27696_10_gram45_run64_eq : (box27696_10_gram45_run32.bind (run row27696Orientation.signs 9 0x109590759174907497549173507397537162)) = box27696_10_gram45_run64 := by decide +kernel

private theorem box27696_10_gram45_run : box27696_10_gram44_left.bind (run row27696Orientation.signs 73 0x109590759174907497549173507397537162706254715371735160312130321063b932b9b3a76187a38671869276975371627351b3212130321063b932a9a3b8b3a7a2879276b1766184975371627351b3212130321032a982b784a7a287b176b184618471628261213032a9a4b784a7a3869276a695a395a475618475baa3b8a8b7a6b7a4b764b754b782b797b695b6b576) = box27696_10_gram45_run64 :=
  run_from_eq row27696Orientation.signs 32 41 0x109590759174907497549173507397537162706254715371735160312130321063b932b9b3a76187a38671869276975371627351b3212130321063b932a9a3b8b3a7a2879276b1766184975371627351b3212130321032a982b784a7a287b176b184618471628261213032a9a4b784a7a3869276a695a395a475618475baa3b8a8b7a6b7a4b764b754b782b797b695b6b576 box27696_10_gram45_run0_eq (run_from_eq row27696Orientation.signs 32 9 0x109590759174907497549173507397537162706254715371735160312130321063b932b9b3a76187a38671869276975371627351b3212130321063b932a9a3b8b3a7a2879276b1766184975371627351b321 box27696_10_gram45_run32_eq (box27696_10_gram45_run64_eq))

def box27696_10_gram45 : Tree 12 := .close 73 0x109590759174907497549173507397537162706254715371735160312130321063b932b9b3a76187a38671869276975371627351b3212130321063b932a9a3b8b3a7a2879276b1766184975371627351b3212130321032a982b784a7a287b176b184618471628261213032a9a4b784a7a3869276a695a395a475618475baa3b8a8b7a6b7a4b764b754b782b797b695b6b576
private theorem box27696_10_gram45_checked : box27696_10_gram45.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram45_run (by decide +kernel)

private def box27696_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram44_right.bind (run row27696Orientation.signs 11 0x32102130321021303210213032767385618585baa8b7))).map Grid.toRows)
private def box27696_10_gram46_run0 : Option (Grid 12) := box27696_10_gram46_run0Rows.map Grid.ofRows
private theorem box27696_10_gram46_run0_eq : (box27696_10_gram44_right.bind (run row27696Orientation.signs 11 0x32102130321021303210213032767385618585baa8b7)) = box27696_10_gram46_run0 := by decide +kernel

private theorem box27696_10_gram46_run : box27696_10_gram44_right.bind (run row27696Orientation.signs 11 0x32102130321021303210213032767385618585baa8b7) = box27696_10_gram46_run0 :=
  box27696_10_gram46_run0_eq

private def box27696_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram46_run0 0 0 6 7 (113587291806885) false).map Grid.toRows)
private def box27696_10_gram46_left : Option (Grid 12) := box27696_10_gram46_leftRows.map Grid.ofRows
private theorem box27696_10_gram46_left_eq : splitChild? row27696Orientation.signs box27696_10_gram46_run0 0 0 6 7 (113587291806885) false = box27696_10_gram46_left := by decide +kernel

private def box27696_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram46_run0 0 0 6 7 (113587291806885) true).map Grid.toRows)
private def box27696_10_gram46_right : Option (Grid 12) := box27696_10_gram46_rightRows.map Grid.ofRows
private theorem box27696_10_gram46_right_eq : splitChild? row27696Orientation.signs box27696_10_gram46_run0 0 0 6 7 (113587291806885) true = box27696_10_gram46_right := by decide +kernel

private def box27696_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram46_left.bind (run row27696Orientation.signs 31 0x762121303210327621766372617271627351213032107186327663727162867173512130321061877186327671627351213032107162213075bab5763276))).map Grid.toRows)
private def box27696_10_gram47_run0 : Option (Grid 12) := box27696_10_gram47_run0Rows.map Grid.ofRows
private theorem box27696_10_gram47_run0_eq : (box27696_10_gram46_left.bind (run row27696Orientation.signs 31 0x762121303210327621766372617271627351213032107186327663727162867173512130321061877186327671627351213032107162213075bab5763276)) = box27696_10_gram47_run0 := by decide +kernel

private theorem box27696_10_gram47_run : box27696_10_gram46_left.bind (run row27696Orientation.signs 31 0x762121303210327621766372617271627351213032107186327663727162867173512130321061877186327671627351213032107162213075bab5763276) = box27696_10_gram47_run0 :=
  box27696_10_gram47_run0_eq

def box27696_10_gram47 : Tree 12 := .close 31 0x762121303210327621766372617271627351213032107186327663727162867173512130321061877186327671627351213032107162213075bab5763276
private theorem box27696_10_gram47_checked : box27696_10_gram47.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram47_run (by decide +kernel)

private def box27696_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram46_right.bind (run row27696Orientation.signs 8 0x76212130618771863276867563727162))).map Grid.toRows)
private def box27696_10_gram48_run0 : Option (Grid 12) := box27696_10_gram48_run0Rows.map Grid.ofRows
private theorem box27696_10_gram48_run0_eq : (box27696_10_gram46_right.bind (run row27696Orientation.signs 8 0x76212130618771863276867563727162)) = box27696_10_gram48_run0 := by decide +kernel

private theorem box27696_10_gram48_run : box27696_10_gram46_right.bind (run row27696Orientation.signs 8 0x76212130618771863276867563727162) = box27696_10_gram48_run0 :=
  box27696_10_gram48_run0_eq

def box27696_10_gram48 : Tree 12 := .close 8 0x76212130618771863276867563727162
private theorem box27696_10_gram48_checked : box27696_10_gram48.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram48_run (by decide +kernel)

def box27696_10_gram46 : Tree 12 := .split 11 0x32102130321021303210213032767385618585baa8b7 6 7 (113587291806885) box27696_10_gram47 box27696_10_gram48
private theorem box27696_10_gram46_checked : box27696_10_gram46.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram46_run box27696_10_gram46_left_eq box27696_10_gram46_right_eq box27696_10_gram47_checked box27696_10_gram48_checked

def box27696_10_gram44 : Tree 12 := .split 11 0x32102130321021303210213032103276738575ba8576 7 11 (-89579794597210) box27696_10_gram45 box27696_10_gram46
private theorem box27696_10_gram44_checked : box27696_10_gram44.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram44_run box27696_10_gram44_left_eq box27696_10_gram44_right_eq box27696_10_gram45_checked box27696_10_gram46_checked

private def box27696_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram43_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_10_gram49_run0 : Option (Grid 12) := box27696_10_gram49_run0Rows.map Grid.ofRows
private theorem box27696_10_gram49_run0_eq : (box27696_10_gram43_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_10_gram49_run0 := by decide +kernel

private theorem box27696_10_gram49_run : box27696_10_gram43_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_10_gram49_run0 :=
  box27696_10_gram49_run0_eq

def box27696_10_gram49 : Tree 12 := .close 1 0xb576
private theorem box27696_10_gram49_checked : box27696_10_gram49.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram49_run (by decide +kernel)

def box27696_10_gram43 : Tree 12 := .split 4 0xb36585baa8b7b576 6 7 (129557202782035) box27696_10_gram44 box27696_10_gram49
private theorem box27696_10_gram43_checked : box27696_10_gram43.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram43_run box27696_10_gram43_left_eq box27696_10_gram43_right_eq box27696_10_gram44_checked box27696_10_gram49_checked

private def box27696_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram42_right.bind (run row27696Orientation.signs 2 0xa7b8a8b7))).map Grid.toRows)
private def box27696_10_gram50_run0 : Option (Grid 12) := box27696_10_gram50_run0Rows.map Grid.ofRows
private theorem box27696_10_gram50_run0_eq : (box27696_10_gram42_right.bind (run row27696Orientation.signs 2 0xa7b8a8b7)) = box27696_10_gram50_run0 := by decide +kernel

private theorem box27696_10_gram50_run : box27696_10_gram42_right.bind (run row27696Orientation.signs 2 0xa7b8a8b7) = box27696_10_gram50_run0 :=
  box27696_10_gram50_run0_eq

def box27696_10_gram50 : Tree 12 := .close 2 0xa7b8a8b7
private theorem box27696_10_gram50_checked : box27696_10_gram50.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram50_run (by decide +kernel)

def box27696_10_gram42 : Tree 12 := .split 0 0x0 7 11 (-68218519866506) box27696_10_gram43 box27696_10_gram50
theorem box27696_10_gram42_checked : box27696_10_gram42.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram42_run box27696_10_gram42_left_eq box27696_10_gram42_right_eq box27696_10_gram43_checked box27696_10_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
