module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.Bounds

/-! # Gram checks for row 27696 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27696_11_gram46_run : box27696_11_gram8_right.bind (run row27696Orientation.signs 0 0x0) = box27696_11_gram8_right :=
  run_from_zero row27696Orientation.signs 0 box27696_11_gram8_right

private def box27696_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram8_right 0 0 7 11 (-68453110686722) false).map Grid.toRows)
private def box27696_11_gram46_left : Option (Grid 12) := box27696_11_gram46_leftRows.map Grid.ofRows
private theorem box27696_11_gram46_left_eq : splitChild? row27696Orientation.signs box27696_11_gram8_right 0 0 7 11 (-68453110686722) false = box27696_11_gram46_left := by decide +kernel

private def box27696_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram8_right 0 0 7 11 (-68453110686722) true).map Grid.toRows)
private def box27696_11_gram46_right : Option (Grid 12) := box27696_11_gram46_rightRows.map Grid.ofRows
private theorem box27696_11_gram46_right_eq : splitChild? row27696Orientation.signs box27696_11_gram8_right 0 0 7 11 (-68453110686722) true = box27696_11_gram46_right := by decide +kernel

private def box27696_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram46_left.bind (run row27696Orientation.signs 2 0xb365b576))).map Grid.toRows)
private def box27696_11_gram47_run0 : Option (Grid 12) := box27696_11_gram47_run0Rows.map Grid.ofRows
private theorem box27696_11_gram47_run0_eq : (box27696_11_gram46_left.bind (run row27696Orientation.signs 2 0xb365b576)) = box27696_11_gram47_run0 := by decide +kernel

private theorem box27696_11_gram47_run : box27696_11_gram46_left.bind (run row27696Orientation.signs 2 0xb365b576) = box27696_11_gram47_run0 :=
  box27696_11_gram47_run0_eq

private def box27696_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram47_run0 0 0 6 7 (128224375311780) false).map Grid.toRows)
private def box27696_11_gram47_left : Option (Grid 12) := box27696_11_gram47_leftRows.map Grid.ofRows
private theorem box27696_11_gram47_left_eq : splitChild? row27696Orientation.signs box27696_11_gram47_run0 0 0 6 7 (128224375311780) false = box27696_11_gram47_left := by decide +kernel

private def box27696_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram47_run0 0 0 6 7 (128224375311780) true).map Grid.toRows)
private def box27696_11_gram47_right : Option (Grid 12) := box27696_11_gram47_rightRows.map Grid.ofRows
private theorem box27696_11_gram47_right_eq : splitChild? row27696Orientation.signs box27696_11_gram47_run0 0 0 6 7 (128224375311780) true = box27696_11_gram47_right := by decide +kernel

private def box27696_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram47_left.bind (run row27696Orientation.signs 2 0x75ba8576))).map Grid.toRows)
private def box27696_11_gram48_run0 : Option (Grid 12) := box27696_11_gram48_run0Rows.map Grid.ofRows
private theorem box27696_11_gram48_run0_eq : (box27696_11_gram47_left.bind (run row27696Orientation.signs 2 0x75ba8576)) = box27696_11_gram48_run0 := by decide +kernel

private theorem box27696_11_gram48_run : box27696_11_gram47_left.bind (run row27696Orientation.signs 2 0x75ba8576) = box27696_11_gram48_run0 :=
  box27696_11_gram48_run0_eq

private def box27696_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram48_run0 0 0 7 11 (-89385585287854) false).map Grid.toRows)
private def box27696_11_gram48_left : Option (Grid 12) := box27696_11_gram48_leftRows.map Grid.ofRows
private theorem box27696_11_gram48_left_eq : splitChild? row27696Orientation.signs box27696_11_gram48_run0 0 0 7 11 (-89385585287854) false = box27696_11_gram48_left := by decide +kernel

private def box27696_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram48_run0 0 0 7 11 (-89385585287854) true).map Grid.toRows)
private def box27696_11_gram48_right : Option (Grid 12) := box27696_11_gram48_rightRows.map Grid.ofRows
private theorem box27696_11_gram48_right_eq : splitChild? row27696Orientation.signs box27696_11_gram48_run0 0 0 7 11 (-89385585287854) true = box27696_11_gram48_right := by decide +kernel

private def box27696_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram48_left.bind (run row27696Orientation.signs 32 0x613063b9b3a7618760727162735170516031b3212130321063b932b9a3b8b3a7618771869276b17650739753716270628671537173516031b3212130321063b932b9a3b8b3a7618771869276b1769753716286717351b3212130321032a9a3b8b3a771869276b176975371627351b32121303210b17671622130321032a9a2872130321032a982b7a28782612130321061842130321084a7213032a9a4b7a3869276a695a395a47575baa3b8a8b7a6b764b754b782b797b695b6b576))).map Grid.toRows)
private def box27696_11_gram49_run0 : Option (Grid 12) := box27696_11_gram49_run0Rows.map Grid.ofRows
private theorem box27696_11_gram49_run0_eq : (box27696_11_gram48_left.bind (run row27696Orientation.signs 32 0x613063b9b3a7618760727162735170516031b3212130321063b932b9a3b8b3a7618771869276b17650739753716270628671537173516031b3212130321063b932b9a3b8b3a7618771869276b1769753716286717351b3212130321032a9a3b8b3a771869276b176975371627351b32121303210b17671622130321032a9a2872130321032a982b7a28782612130321061842130321084a7213032a9a4b7a3869276a695a395a47575baa3b8a8b7a6b764b754b782b797b695b6b576)) = box27696_11_gram49_run0 := by decide +kernel

private def box27696_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram49_run0.bind (run row27696Orientation.signs 32 0x613063b9b3a7618760727162735170516031b3212130321063b932b9a3b8b3a7618771869276b17650739753716270628671537173516031b3212130321063b932b9a3b8b3a7618771869276b1769753716286717351b3212130321032a9a3b8b3a771869276b176975371627351b32121303210b176716221303210))).map Grid.toRows)
private def box27696_11_gram49_run32 : Option (Grid 12) := box27696_11_gram49_run32Rows.map Grid.ofRows
private theorem box27696_11_gram49_run32_eq : (box27696_11_gram49_run0.bind (run row27696Orientation.signs 32 0x613063b9b3a7618760727162735170516031b3212130321063b932b9a3b8b3a7618771869276b17650739753716270628671537173516031b3212130321063b932b9a3b8b3a7618771869276b1769753716286717351b3212130321032a9a3b8b3a771869276b176975371627351b32121303210b176716221303210)) = box27696_11_gram49_run32 := by decide +kernel

private def box27696_11_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram49_run32.bind (run row27696Orientation.signs 30 0x613063b9b3a7618760727162735170516031b3212130321063b932b9a3b8b3a7618771869276b17650739753716270628671537173516031b3212130))).map Grid.toRows)
private def box27696_11_gram49_run64 : Option (Grid 12) := box27696_11_gram49_run64Rows.map Grid.ofRows
private theorem box27696_11_gram49_run64_eq : (box27696_11_gram49_run32.bind (run row27696Orientation.signs 30 0x613063b9b3a7618760727162735170516031b3212130321063b932b9a3b8b3a7618771869276b17650739753716270628671537173516031b3212130)) = box27696_11_gram49_run64 := by decide +kernel

private theorem box27696_11_gram49_run : box27696_11_gram48_left.bind (run row27696Orientation.signs 94 0x613063b9b3a7618760727162735170516031b3212130321063b932b9a3b8b3a7618771869276b17650739753716270628671537173516031b3212130321063b932b9a3b8b3a7618771869276b1769753716286717351b3212130321032a9a3b8b3a771869276b176975371627351b32121303210b17671622130321032a9a2872130321032a982b7a28782612130321061842130321084a7213032a9a4b7a3869276a695a395a47575baa3b8a8b7a6b764b754b782b797b695b6b576) = box27696_11_gram49_run64 :=
  run_from_eq row27696Orientation.signs 32 62 0x613063b9b3a7618760727162735170516031b3212130321063b932b9a3b8b3a7618771869276b17650739753716270628671537173516031b3212130321063b932b9a3b8b3a7618771869276b1769753716286717351b3212130321032a9a3b8b3a771869276b176975371627351b32121303210b17671622130321032a9a2872130321032a982b7a28782612130321061842130321084a7213032a9a4b7a3869276a695a395a47575baa3b8a8b7a6b764b754b782b797b695b6b576 box27696_11_gram49_run0_eq (run_from_eq row27696Orientation.signs 32 30 0x613063b9b3a7618760727162735170516031b3212130321063b932b9a3b8b3a7618771869276b17650739753716270628671537173516031b3212130321063b932b9a3b8b3a7618771869276b1769753716286717351b3212130321032a9a3b8b3a771869276b176975371627351b32121303210b176716221303210 box27696_11_gram49_run32_eq (box27696_11_gram49_run64_eq))

def box27696_11_gram49 : Tree 12 := .close 94 0x613063b9b3a7618760727162735170516031b3212130321063b932b9a3b8b3a7618771869276b17650739753716270628671537173516031b3212130321063b932b9a3b8b3a7618771869276b1769753716286717351b3212130321032a9a3b8b3a771869276b176975371627351b32121303210b17671622130321032a9a2872130321032a982b7a28782612130321061842130321084a7213032a9a4b7a3869276a695a395a47575baa3b8a8b7a6b764b754b782b797b695b6b576
private theorem box27696_11_gram49_checked : box27696_11_gram49.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box27696_11_gram49_run (by decide +kernel)

private def box27696_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram48_right.bind (run row27696Orientation.signs 11 0x32102130321021303210213032767385618585baa8b7))).map Grid.toRows)
private def box27696_11_gram50_run0 : Option (Grid 12) := box27696_11_gram50_run0Rows.map Grid.ofRows
private theorem box27696_11_gram50_run0_eq : (box27696_11_gram48_right.bind (run row27696Orientation.signs 11 0x32102130321021303210213032767385618585baa8b7)) = box27696_11_gram50_run0 := by decide +kernel

private theorem box27696_11_gram50_run : box27696_11_gram48_right.bind (run row27696Orientation.signs 11 0x32102130321021303210213032767385618585baa8b7) = box27696_11_gram50_run0 :=
  box27696_11_gram50_run0_eq

private def box27696_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram50_run0 0 0 6 7 (112638758509058) false).map Grid.toRows)
private def box27696_11_gram50_left : Option (Grid 12) := box27696_11_gram50_leftRows.map Grid.ofRows
private theorem box27696_11_gram50_left_eq : splitChild? row27696Orientation.signs box27696_11_gram50_run0 0 0 6 7 (112638758509058) false = box27696_11_gram50_left := by decide +kernel

private def box27696_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram50_run0 0 0 6 7 (112638758509058) true).map Grid.toRows)
private def box27696_11_gram50_right : Option (Grid 12) := box27696_11_gram50_rightRows.map Grid.ofRows
private theorem box27696_11_gram50_right_eq : splitChild? row27696Orientation.signs box27696_11_gram50_run0 0 0 6 7 (112638758509058) true = box27696_11_gram50_right := by decide +kernel

private def box27696_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram50_left.bind (run row27696Orientation.signs 32 0x76212130321071863276217663726172716286717351213032106187718632767162867173512130321061877186327671628671735121303210618771863276716273512130321061877162213032106187327673857162213075bab5763276))).map Grid.toRows)
private def box27696_11_gram51_run0 : Option (Grid 12) := box27696_11_gram51_run0Rows.map Grid.ofRows
private theorem box27696_11_gram51_run0_eq : (box27696_11_gram50_left.bind (run row27696Orientation.signs 32 0x76212130321071863276217663726172716286717351213032106187718632767162867173512130321061877186327671628671735121303210618771863276716273512130321061877162213032106187327673857162213075bab5763276)) = box27696_11_gram51_run0 := by decide +kernel

private def box27696_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram51_run0.bind (run row27696Orientation.signs 16 0x7621213032107186327621766372617271628671735121303210618771863276))).map Grid.toRows)
private def box27696_11_gram51_run32 : Option (Grid 12) := box27696_11_gram51_run32Rows.map Grid.ofRows
private theorem box27696_11_gram51_run32_eq : (box27696_11_gram51_run0.bind (run row27696Orientation.signs 16 0x7621213032107186327621766372617271628671735121303210618771863276)) = box27696_11_gram51_run32 := by decide +kernel

private theorem box27696_11_gram51_run : box27696_11_gram50_left.bind (run row27696Orientation.signs 48 0x76212130321071863276217663726172716286717351213032106187718632767162867173512130321061877186327671628671735121303210618771863276716273512130321061877162213032106187327673857162213075bab5763276) = box27696_11_gram51_run32 :=
  run_from_eq row27696Orientation.signs 32 16 0x76212130321071863276217663726172716286717351213032106187718632767162867173512130321061877186327671628671735121303210618771863276716273512130321061877162213032106187327673857162213075bab5763276 box27696_11_gram51_run0_eq (box27696_11_gram51_run32_eq)

def box27696_11_gram51 : Tree 12 := .close 48 0x76212130321071863276217663726172716286717351213032106187718632767162867173512130321061877186327671628671735121303210618771863276716273512130321061877162213032106187327673857162213075bab5763276
private theorem box27696_11_gram51_checked : box27696_11_gram51.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box27696_11_gram51_run (by decide +kernel)

private def box27696_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram50_right.bind (run row27696Orientation.signs 4 0x6172213071863276))).map Grid.toRows)
private def box27696_11_gram52_run0 : Option (Grid 12) := box27696_11_gram52_run0Rows.map Grid.ofRows
private theorem box27696_11_gram52_run0_eq : (box27696_11_gram50_right.bind (run row27696Orientation.signs 4 0x6172213071863276)) = box27696_11_gram52_run0 := by decide +kernel

private theorem box27696_11_gram52_run : box27696_11_gram50_right.bind (run row27696Orientation.signs 4 0x6172213071863276) = box27696_11_gram52_run0 :=
  box27696_11_gram52_run0_eq

def box27696_11_gram52 : Tree 12 := .close 4 0x6172213071863276
private theorem box27696_11_gram52_checked : box27696_11_gram52.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram52_run (by decide +kernel)

def box27696_11_gram50 : Tree 12 := .split 11 0x32102130321021303210213032767385618585baa8b7 6 7 (112638758509058) box27696_11_gram51 box27696_11_gram52
private theorem box27696_11_gram50_checked : box27696_11_gram50.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box27696_11_gram50_run box27696_11_gram50_left_eq box27696_11_gram50_right_eq box27696_11_gram51_checked box27696_11_gram52_checked

def box27696_11_gram48 : Tree 12 := .split 2 0x75ba8576 7 11 (-89385585287854) box27696_11_gram49 box27696_11_gram50
private theorem box27696_11_gram48_checked : box27696_11_gram48.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram48_run box27696_11_gram48_left_eq box27696_11_gram48_right_eq box27696_11_gram49_checked box27696_11_gram50_checked

private def box27696_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram47_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_11_gram53_run0 : Option (Grid 12) := box27696_11_gram53_run0Rows.map Grid.ofRows
private theorem box27696_11_gram53_run0_eq : (box27696_11_gram47_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_11_gram53_run0 := by decide +kernel

private theorem box27696_11_gram53_run : box27696_11_gram47_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_11_gram53_run0 :=
  box27696_11_gram53_run0_eq

def box27696_11_gram53 : Tree 12 := .close 1 0xb576
private theorem box27696_11_gram53_checked : box27696_11_gram53.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram53_run (by decide +kernel)

def box27696_11_gram47 : Tree 12 := .split 2 0xb365b576 6 7 (128224375311780) box27696_11_gram48 box27696_11_gram53
private theorem box27696_11_gram47_checked : box27696_11_gram47.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram47_run box27696_11_gram47_left_eq box27696_11_gram47_right_eq box27696_11_gram48_checked box27696_11_gram53_checked

private def box27696_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram46_right.bind (run row27696Orientation.signs 2 0xa7b8a8b7))).map Grid.toRows)
private def box27696_11_gram54_run0 : Option (Grid 12) := box27696_11_gram54_run0Rows.map Grid.ofRows
private theorem box27696_11_gram54_run0_eq : (box27696_11_gram46_right.bind (run row27696Orientation.signs 2 0xa7b8a8b7)) = box27696_11_gram54_run0 := by decide +kernel

private theorem box27696_11_gram54_run : box27696_11_gram46_right.bind (run row27696Orientation.signs 2 0xa7b8a8b7) = box27696_11_gram54_run0 :=
  box27696_11_gram54_run0_eq

def box27696_11_gram54 : Tree 12 := .close 2 0xa7b8a8b7
private theorem box27696_11_gram54_checked : box27696_11_gram54.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram54_run (by decide +kernel)

def box27696_11_gram46 : Tree 12 := .split 0 0x0 7 11 (-68453110686722) box27696_11_gram47 box27696_11_gram54
theorem box27696_11_gram46_checked : box27696_11_gram46.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27696_11_gram46_run box27696_11_gram46_left_eq box27696_11_gram46_right_eq box27696_11_gram47_checked box27696_11_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
