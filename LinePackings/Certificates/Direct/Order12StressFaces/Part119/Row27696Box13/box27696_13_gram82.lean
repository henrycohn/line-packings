module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds

/-! # Gram checks for row 27696 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram12_right.bind (run row27696Orientation.signs 2 0x71868576))).map Grid.toRows)
private def box27696_13_gram82_run0 : Option (Grid 12) := box27696_13_gram82_run0Rows.map Grid.ofRows
private theorem box27696_13_gram82_run0_eq : (box27696_13_gram12_right.bind (run row27696Orientation.signs 2 0x71868576)) = box27696_13_gram82_run0 := by decide +kernel

private theorem box27696_13_gram82_run : box27696_13_gram12_right.bind (run row27696Orientation.signs 2 0x71868576) = box27696_13_gram82_run0 :=
  box27696_13_gram82_run0_eq

private def box27696_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram82_run0 0 0 7 11 (-68899755570323) false).map Grid.toRows)
private def box27696_13_gram82_left : Option (Grid 12) := box27696_13_gram82_leftRows.map Grid.ofRows
private theorem box27696_13_gram82_left_eq : splitChild? row27696Orientation.signs box27696_13_gram82_run0 0 0 7 11 (-68899755570323) false = box27696_13_gram82_left := by decide +kernel

private def box27696_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram82_run0 0 0 7 11 (-68899755570323) true).map Grid.toRows)
private def box27696_13_gram82_right : Option (Grid 12) := box27696_13_gram82_rightRows.map Grid.ofRows
private theorem box27696_13_gram82_right_eq : splitChild? row27696Orientation.signs box27696_13_gram82_run0 0 0 7 11 (-68899755570323) true = box27696_13_gram82_right := by decide +kernel

private theorem box27696_13_gram83_run : box27696_13_gram82_left.bind (run row27696Orientation.signs 0 0x0) = box27696_13_gram82_left :=
  run_from_zero row27696Orientation.signs 0 box27696_13_gram82_left

private def box27696_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram82_left 0 0 6 7 (125445960851406) false).map Grid.toRows)
private def box27696_13_gram83_left : Option (Grid 12) := box27696_13_gram83_leftRows.map Grid.ofRows
private theorem box27696_13_gram83_left_eq : splitChild? row27696Orientation.signs box27696_13_gram82_left 0 0 6 7 (125445960851406) false = box27696_13_gram83_left := by decide +kernel

private def box27696_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram82_left 0 0 6 7 (125445960851406) true).map Grid.toRows)
private def box27696_13_gram83_right : Option (Grid 12) := box27696_13_gram83_rightRows.map Grid.ofRows
private theorem box27696_13_gram83_right_eq : splitChild? row27696Orientation.signs box27696_13_gram82_left 0 0 6 7 (125445960851406) true = box27696_13_gram83_right := by decide +kernel

private def box27696_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram83_left.bind (run row27696Orientation.signs 2 0x75bab576))).map Grid.toRows)
private def box27696_13_gram84_run0 : Option (Grid 12) := box27696_13_gram84_run0Rows.map Grid.ofRows
private theorem box27696_13_gram84_run0_eq : (box27696_13_gram83_left.bind (run row27696Orientation.signs 2 0x75bab576)) = box27696_13_gram84_run0 := by decide +kernel

private theorem box27696_13_gram84_run : box27696_13_gram83_left.bind (run row27696Orientation.signs 2 0x75bab576) = box27696_13_gram84_run0 :=
  box27696_13_gram84_run0_eq

private def box27696_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram84_run0 0 0 7 11 (-88960452226129) false).map Grid.toRows)
private def box27696_13_gram84_left : Option (Grid 12) := box27696_13_gram84_leftRows.map Grid.ofRows
private theorem box27696_13_gram84_left_eq : splitChild? row27696Orientation.signs box27696_13_gram84_run0 0 0 7 11 (-88960452226129) false = box27696_13_gram84_left := by decide +kernel

private def box27696_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram84_run0 0 0 7 11 (-88960452226129) true).map Grid.toRows)
private def box27696_13_gram84_right : Option (Grid 12) := box27696_13_gram84_rightRows.map Grid.ofRows
private theorem box27696_13_gram84_right_eq : splitChild? row27696Orientation.signs box27696_13_gram84_run0 0 0 7 11 (-88960452226129) true = box27696_13_gram84_right := by decide +kernel

private def box27696_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram84_left.bind (run row27696Orientation.signs 21 0x73b8b37561842130321084a7a4b7b4963276a3957385a47585ba75baa8b764b754b7a39797b695b6b576))).map Grid.toRows)
private def box27696_13_gram85_run0 : Option (Grid 12) := box27696_13_gram85_run0Rows.map Grid.ofRows
private theorem box27696_13_gram85_run0_eq : (box27696_13_gram84_left.bind (run row27696Orientation.signs 21 0x73b8b37561842130321084a7a4b7b4963276a3957385a47585ba75baa8b764b754b7a39797b695b6b576)) = box27696_13_gram85_run0 := by decide +kernel

private theorem box27696_13_gram85_run : box27696_13_gram84_left.bind (run row27696Orientation.signs 21 0x73b8b37561842130321084a7a4b7b4963276a3957385a47585ba75baa8b764b754b7a39797b695b6b576) = box27696_13_gram85_run0 :=
  box27696_13_gram85_run0_eq

private def box27696_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram85_run0 0 0 6 7 (110634848959658) false).map Grid.toRows)
private def box27696_13_gram85_left : Option (Grid 12) := box27696_13_gram85_leftRows.map Grid.ofRows
private theorem box27696_13_gram85_left_eq : splitChild? row27696Orientation.signs box27696_13_gram85_run0 0 0 6 7 (110634848959658) false = box27696_13_gram85_left := by decide +kernel

private def box27696_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram85_run0 0 0 6 7 (110634848959658) true).map Grid.toRows)
private def box27696_13_gram85_right : Option (Grid 12) := box27696_13_gram85_rightRows.map Grid.ofRows
private theorem box27696_13_gram85_right_eq : splitChild? row27696Orientation.signs box27696_13_gram85_run0 0 0 6 7 (110634848959658) true = box27696_13_gram85_right := by decide +kernel

private def box27696_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram85_left.bind (run row27696Orientation.signs 32 0x76212130321032b9b3a77186217661727162867173512130321032a9a3b8a287618771868276b37571628671b2617351b3212130321032a9a287b17671622130321032a982b7a3869276826121303210a6b797b6327621303210))).map Grid.toRows)
private def box27696_13_gram86_run0 : Option (Grid 12) := box27696_13_gram86_run0Rows.map Grid.ofRows
private theorem box27696_13_gram86_run0_eq : (box27696_13_gram85_left.bind (run row27696Orientation.signs 32 0x76212130321032b9b3a77186217661727162867173512130321032a9a3b8a287618771868276b37571628671b2617351b3212130321032a9a287b17671622130321032a982b7a3869276826121303210a6b797b6327621303210)) = box27696_13_gram86_run0 := by decide +kernel

private def box27696_13_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram86_run0.bind (run row27696Orientation.signs 13 0x76212130321032b9b3a771862176617271628671735121303210))).map Grid.toRows)
private def box27696_13_gram86_run32 : Option (Grid 12) := box27696_13_gram86_run32Rows.map Grid.ofRows
private theorem box27696_13_gram86_run32_eq : (box27696_13_gram86_run0.bind (run row27696Orientation.signs 13 0x76212130321032b9b3a771862176617271628671735121303210)) = box27696_13_gram86_run32 := by decide +kernel

private theorem box27696_13_gram86_run : box27696_13_gram85_left.bind (run row27696Orientation.signs 45 0x76212130321032b9b3a77186217661727162867173512130321032a9a3b8a287618771868276b37571628671b2617351b3212130321032a9a287b17671622130321032a982b7a3869276826121303210a6b797b6327621303210) = box27696_13_gram86_run32 :=
  run_from_eq row27696Orientation.signs 32 13 0x76212130321032b9b3a77186217661727162867173512130321032a9a3b8a287618771868276b37571628671b2617351b3212130321032a9a287b17671622130321032a982b7a3869276826121303210a6b797b6327621303210 box27696_13_gram86_run0_eq (box27696_13_gram86_run32_eq)

def box27696_13_gram86 : Tree 12 := .close 45 0x76212130321032b9b3a77186217661727162867173512130321032a9a3b8a287618771868276b37571628671b2617351b3212130321032a9a287b17671622130321032a982b7a3869276826121303210a6b797b6327621303210
private theorem box27696_13_gram86_checked : box27696_13_gram86.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram86_run (by decide +kernel)

private def box27696_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram85_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_13_gram87_run0 : Option (Grid 12) := box27696_13_gram87_run0Rows.map Grid.ofRows
private theorem box27696_13_gram87_run0_eq : (box27696_13_gram85_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_13_gram87_run0 := by decide +kernel

private theorem box27696_13_gram87_run : box27696_13_gram85_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_13_gram87_run0 :=
  box27696_13_gram87_run0_eq

def box27696_13_gram87 : Tree 12 := .close 1 0xb576
private theorem box27696_13_gram87_checked : box27696_13_gram87.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram87_run (by decide +kernel)

def box27696_13_gram85 : Tree 12 := .split 21 0x73b8b37561842130321084a7a4b7b4963276a3957385a47585ba75baa8b764b754b7a39797b695b6b576 6 7 (110634848959658) box27696_13_gram86 box27696_13_gram87
private theorem box27696_13_gram85_checked : box27696_13_gram85.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram85_run box27696_13_gram85_left_eq box27696_13_gram85_right_eq box27696_13_gram86_checked box27696_13_gram87_checked

private def box27696_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram84_right.bind (run row27696Orientation.signs 9 0x321021303210213032767385618585baa8b7))).map Grid.toRows)
private def box27696_13_gram88_run0 : Option (Grid 12) := box27696_13_gram88_run0Rows.map Grid.ofRows
private theorem box27696_13_gram88_run0_eq : (box27696_13_gram84_right.bind (run row27696Orientation.signs 9 0x321021303210213032767385618585baa8b7)) = box27696_13_gram88_run0 := by decide +kernel

private theorem box27696_13_gram88_run : box27696_13_gram84_right.bind (run row27696Orientation.signs 9 0x321021303210213032767385618585baa8b7) = box27696_13_gram88_run0 :=
  box27696_13_gram88_run0_eq

private def box27696_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram88_run0 0 0 6 7 (110634848959658) false).map Grid.toRows)
private def box27696_13_gram88_left : Option (Grid 12) := box27696_13_gram88_leftRows.map Grid.ofRows
private theorem box27696_13_gram88_left_eq : splitChild? row27696Orientation.signs box27696_13_gram88_run0 0 0 6 7 (110634848959658) false = box27696_13_gram88_left := by decide +kernel

private def box27696_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram88_run0 0 0 6 7 (110634848959658) true).map Grid.toRows)
private def box27696_13_gram88_right : Option (Grid 12) := box27696_13_gram88_rightRows.map Grid.ofRows
private theorem box27696_13_gram88_right_eq : splitChild? row27696Orientation.signs box27696_13_gram88_run0 0 0 6 7 (110634848959658) true = box27696_13_gram88_right := by decide +kernel

private def box27696_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram88_left.bind (run row27696Orientation.signs 6 0x827171622130321021303276))).map Grid.toRows)
private def box27696_13_gram89_run0 : Option (Grid 12) := box27696_13_gram89_run0Rows.map Grid.ofRows
private theorem box27696_13_gram89_run0_eq : (box27696_13_gram88_left.bind (run row27696Orientation.signs 6 0x827171622130321021303276)) = box27696_13_gram89_run0 := by decide +kernel

private theorem box27696_13_gram89_run : box27696_13_gram88_left.bind (run row27696Orientation.signs 6 0x827171622130321021303276) = box27696_13_gram89_run0 :=
  box27696_13_gram89_run0_eq

private def box27696_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram89_run0 0 0 7 11 (-78930103898226) false).map Grid.toRows)
private def box27696_13_gram89_left : Option (Grid 12) := box27696_13_gram89_leftRows.map Grid.ofRows
private theorem box27696_13_gram89_left_eq : splitChild? row27696Orientation.signs box27696_13_gram89_run0 0 0 7 11 (-78930103898226) false = box27696_13_gram89_left := by decide +kernel

private def box27696_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram89_run0 0 0 7 11 (-78930103898226) true).map Grid.toRows)
private def box27696_13_gram89_right : Option (Grid 12) := box27696_13_gram89_rightRows.map Grid.ofRows
private theorem box27696_13_gram89_right_eq : splitChild? row27696Orientation.signs box27696_13_gram89_run0 0 0 7 11 (-78930103898226) true = box27696_13_gram89_right := by decide +kernel

private def box27696_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram89_left.bind (run row27696Orientation.signs 32 0x718632767162867173512130321061877186327671628671735121303210618732767162735121303210618732767162735121303210618732767162735121303210618732767162735121303210327661757162735121303210327671627351213032103276617571627351213032107162213032767385617585ba75baa8b7b576))).map Grid.toRows)
private def box27696_13_gram90_run0 : Option (Grid 12) := box27696_13_gram90_run0Rows.map Grid.ofRows
private theorem box27696_13_gram90_run0_eq : (box27696_13_gram89_left.bind (run row27696Orientation.signs 32 0x718632767162867173512130321061877186327671628671735121303210618732767162735121303210618732767162735121303210618732767162735121303210618732767162735121303210327661757162735121303210327671627351213032103276617571627351213032107162213032767385617585ba75baa8b7b576)) = box27696_13_gram90_run0 := by decide +kernel

private def box27696_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram90_run0.bind (run row27696Orientation.signs 32 0x718632767162867173512130321061877186327671628671735121303210618732767162735121303210618732767162735121303210618732767162735121303210))).map Grid.toRows)
private def box27696_13_gram90_run32 : Option (Grid 12) := box27696_13_gram90_run32Rows.map Grid.ofRows
private theorem box27696_13_gram90_run32_eq : (box27696_13_gram90_run0.bind (run row27696Orientation.signs 32 0x718632767162867173512130321061877186327671628671735121303210618732767162735121303210618732767162735121303210618732767162735121303210)) = box27696_13_gram90_run32 := by decide +kernel

private def box27696_13_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram90_run32.bind (run row27696Orientation.signs 1 0x7186))).map Grid.toRows)
private def box27696_13_gram90_run64 : Option (Grid 12) := box27696_13_gram90_run64Rows.map Grid.ofRows
private theorem box27696_13_gram90_run64_eq : (box27696_13_gram90_run32.bind (run row27696Orientation.signs 1 0x7186)) = box27696_13_gram90_run64 := by decide +kernel

private theorem box27696_13_gram90_run : box27696_13_gram89_left.bind (run row27696Orientation.signs 65 0x718632767162867173512130321061877186327671628671735121303210618732767162735121303210618732767162735121303210618732767162735121303210618732767162735121303210327661757162735121303210327671627351213032103276617571627351213032107162213032767385617585ba75baa8b7b576) = box27696_13_gram90_run64 :=
  run_from_eq row27696Orientation.signs 32 33 0x718632767162867173512130321061877186327671628671735121303210618732767162735121303210618732767162735121303210618732767162735121303210618732767162735121303210327661757162735121303210327671627351213032103276617571627351213032107162213032767385617585ba75baa8b7b576 box27696_13_gram90_run0_eq (run_from_eq row27696Orientation.signs 32 1 0x718632767162867173512130321061877186327671628671735121303210618732767162735121303210618732767162735121303210618732767162735121303210 box27696_13_gram90_run32_eq (box27696_13_gram90_run64_eq))

private def box27696_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram90_run64 0 0 6 7 (103229293013784) false).map Grid.toRows)
private def box27696_13_gram90_left : Option (Grid 12) := box27696_13_gram90_leftRows.map Grid.ofRows
private theorem box27696_13_gram90_left_eq : splitChild? row27696Orientation.signs box27696_13_gram90_run64 0 0 6 7 (103229293013784) false = box27696_13_gram90_left := by decide +kernel

private def box27696_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram90_run64 0 0 6 7 (103229293013784) true).map Grid.toRows)
private def box27696_13_gram90_right : Option (Grid 12) := box27696_13_gram90_rightRows.map Grid.ofRows
private theorem box27696_13_gram90_right_eq : splitChild? row27696Orientation.signs box27696_13_gram90_run64 0 0 6 7 (103229293013784) true = box27696_13_gram90_right := by decide +kernel

private def box27696_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram90_left.bind (run row27696Orientation.signs 7 0x7621213032103276217661722130))).map Grid.toRows)
private def box27696_13_gram91_run0 : Option (Grid 12) := box27696_13_gram91_run0Rows.map Grid.ofRows
private theorem box27696_13_gram91_run0_eq : (box27696_13_gram90_left.bind (run row27696Orientation.signs 7 0x7621213032103276217661722130)) = box27696_13_gram91_run0 := by decide +kernel

private theorem box27696_13_gram91_run : box27696_13_gram90_left.bind (run row27696Orientation.signs 7 0x7621213032103276217661722130) = box27696_13_gram91_run0 :=
  box27696_13_gram91_run0_eq

def box27696_13_gram91 : Tree 12 := .close 7 0x7621213032103276217661722130
private theorem box27696_13_gram91_checked : box27696_13_gram91.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram91_run (by decide +kernel)

private def box27696_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram90_right.bind (run row27696Orientation.signs 8 0x32103276217663726172735121303210))).map Grid.toRows)
private def box27696_13_gram92_run0 : Option (Grid 12) := box27696_13_gram92_run0Rows.map Grid.ofRows
private theorem box27696_13_gram92_run0_eq : (box27696_13_gram90_right.bind (run row27696Orientation.signs 8 0x32103276217663726172735121303210)) = box27696_13_gram92_run0 := by decide +kernel

private theorem box27696_13_gram92_run : box27696_13_gram90_right.bind (run row27696Orientation.signs 8 0x32103276217663726172735121303210) = box27696_13_gram92_run0 :=
  box27696_13_gram92_run0_eq

def box27696_13_gram92 : Tree 12 := .close 8 0x32103276217663726172735121303210
private theorem box27696_13_gram92_checked : box27696_13_gram92.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram92_run (by decide +kernel)

def box27696_13_gram90 : Tree 12 := .split 65 0x718632767162867173512130321061877186327671628671735121303210618732767162735121303210618732767162735121303210618732767162735121303210618732767162735121303210327661757162735121303210327671627351213032103276617571627351213032107162213032767385617585ba75baa8b7b576 6 7 (103229293013784) box27696_13_gram91 box27696_13_gram92
private theorem box27696_13_gram90_checked : box27696_13_gram90.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram90_run box27696_13_gram90_left_eq box27696_13_gram90_right_eq box27696_13_gram91_checked box27696_13_gram92_checked

private def box27696_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram89_right.bind (run row27696Orientation.signs 12 0x321071622130a28732767385618585baa8b782b797b6b276))).map Grid.toRows)
private def box27696_13_gram93_run0 : Option (Grid 12) := box27696_13_gram93_run0Rows.map Grid.ofRows
private theorem box27696_13_gram93_run0_eq : (box27696_13_gram89_right.bind (run row27696Orientation.signs 12 0x321071622130a28732767385618585baa8b782b797b6b276)) = box27696_13_gram93_run0 := by decide +kernel

private theorem box27696_13_gram93_run : box27696_13_gram89_right.bind (run row27696Orientation.signs 12 0x321071622130a28732767385618585baa8b782b797b6b276) = box27696_13_gram93_run0 :=
  box27696_13_gram93_run0_eq

private def box27696_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram93_run0 0 0 6 7 (103229293013784) false).map Grid.toRows)
private def box27696_13_gram93_left : Option (Grid 12) := box27696_13_gram93_leftRows.map Grid.ofRows
private theorem box27696_13_gram93_left_eq : splitChild? row27696Orientation.signs box27696_13_gram93_run0 0 0 6 7 (103229293013784) false = box27696_13_gram93_left := by decide +kernel

private def box27696_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram93_run0 0 0 6 7 (103229293013784) true).map Grid.toRows)
private def box27696_13_gram93_right : Option (Grid 12) := box27696_13_gram93_rightRows.map Grid.ofRows
private theorem box27696_13_gram93_right_eq : splitChild? row27696Orientation.signs box27696_13_gram93_run0 0 0 6 7 (103229293013784) true = box27696_13_gram93_right := by decide +kernel

private def box27696_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram93_left.bind (run row27696Orientation.signs 22 0x76212130321032a92197a28761879276719491749173a9b271622130a3b873b882b7b39797b6b27692763276))).map Grid.toRows)
private def box27696_13_gram94_run0 : Option (Grid 12) := box27696_13_gram94_run0Rows.map Grid.ofRows
private theorem box27696_13_gram94_run0_eq : (box27696_13_gram93_left.bind (run row27696Orientation.signs 22 0x76212130321032a92197a28761879276719491749173a9b271622130a3b873b882b7b39797b6b27692763276)) = box27696_13_gram94_run0 := by decide +kernel

private theorem box27696_13_gram94_run : box27696_13_gram93_left.bind (run row27696Orientation.signs 22 0x76212130321032a92197a28761879276719491749173a9b271622130a3b873b882b7b39797b6b27692763276) = box27696_13_gram94_run0 :=
  box27696_13_gram94_run0_eq

def box27696_13_gram94 : Tree 12 := .close 22 0x76212130321032a92197a28761879276719491749173a9b271622130a3b873b882b7b39797b6b27692763276
private theorem box27696_13_gram94_checked : box27696_13_gram94.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram94_run (by decide +kernel)

private def box27696_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram93_right.bind (run row27696Orientation.signs 13 0x71967186917461727162213086b7618797b67186327671628671))).map Grid.toRows)
private def box27696_13_gram95_run0 : Option (Grid 12) := box27696_13_gram95_run0Rows.map Grid.ofRows
private theorem box27696_13_gram95_run0_eq : (box27696_13_gram93_right.bind (run row27696Orientation.signs 13 0x71967186917461727162213086b7618797b67186327671628671)) = box27696_13_gram95_run0 := by decide +kernel

private theorem box27696_13_gram95_run : box27696_13_gram93_right.bind (run row27696Orientation.signs 13 0x71967186917461727162213086b7618797b67186327671628671) = box27696_13_gram95_run0 :=
  box27696_13_gram95_run0_eq

def box27696_13_gram95 : Tree 12 := .close 13 0x71967186917461727162213086b7618797b67186327671628671
private theorem box27696_13_gram95_checked : box27696_13_gram95.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram95_run (by decide +kernel)

def box27696_13_gram93 : Tree 12 := .split 12 0x321071622130a28732767385618585baa8b782b797b6b276 6 7 (103229293013784) box27696_13_gram94 box27696_13_gram95
private theorem box27696_13_gram93_checked : box27696_13_gram93.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram93_run box27696_13_gram93_left_eq box27696_13_gram93_right_eq box27696_13_gram94_checked box27696_13_gram95_checked

def box27696_13_gram89 : Tree 12 := .split 6 0x827171622130321021303276 7 11 (-78930103898226) box27696_13_gram90 box27696_13_gram93
private theorem box27696_13_gram89_checked : box27696_13_gram89.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram89_run box27696_13_gram89_left_eq box27696_13_gram89_right_eq box27696_13_gram90_checked box27696_13_gram93_checked

private def box27696_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram88_right.bind (run row27696Orientation.signs 11 0x32103276217673856172213075867186857632768675))).map Grid.toRows)
private def box27696_13_gram96_run0 : Option (Grid 12) := box27696_13_gram96_run0Rows.map Grid.ofRows
private theorem box27696_13_gram96_run0_eq : (box27696_13_gram88_right.bind (run row27696Orientation.signs 11 0x32103276217673856172213075867186857632768675)) = box27696_13_gram96_run0 := by decide +kernel

private theorem box27696_13_gram96_run : box27696_13_gram88_right.bind (run row27696Orientation.signs 11 0x32103276217673856172213075867186857632768675) = box27696_13_gram96_run0 :=
  box27696_13_gram96_run0_eq

def box27696_13_gram96 : Tree 12 := .close 11 0x32103276217673856172213075867186857632768675
private theorem box27696_13_gram96_checked : box27696_13_gram96.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram88_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram96_run (by decide +kernel)

def box27696_13_gram88 : Tree 12 := .split 9 0x321021303210213032767385618585baa8b7 6 7 (110634848959658) box27696_13_gram89 box27696_13_gram96
private theorem box27696_13_gram88_checked : box27696_13_gram88.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram88_run box27696_13_gram88_left_eq box27696_13_gram88_right_eq box27696_13_gram89_checked box27696_13_gram96_checked

def box27696_13_gram84 : Tree 12 := .split 2 0x75bab576 7 11 (-88960452226129) box27696_13_gram85 box27696_13_gram88
private theorem box27696_13_gram84_checked : box27696_13_gram84.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram84_run box27696_13_gram84_left_eq box27696_13_gram84_right_eq box27696_13_gram85_checked box27696_13_gram88_checked

private def box27696_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram83_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_13_gram97_run0 : Option (Grid 12) := box27696_13_gram97_run0Rows.map Grid.ofRows
private theorem box27696_13_gram97_run0_eq : (box27696_13_gram83_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_13_gram97_run0 := by decide +kernel

private theorem box27696_13_gram97_run : box27696_13_gram83_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_13_gram97_run0 :=
  box27696_13_gram97_run0_eq

def box27696_13_gram97 : Tree 12 := .close 1 0xb576
private theorem box27696_13_gram97_checked : box27696_13_gram97.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram97_run (by decide +kernel)

def box27696_13_gram83 : Tree 12 := .split 0 0x0 6 7 (125445960851406) box27696_13_gram84 box27696_13_gram97
private theorem box27696_13_gram83_checked : box27696_13_gram83.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram83_run box27696_13_gram83_left_eq box27696_13_gram83_right_eq box27696_13_gram84_checked box27696_13_gram97_checked

private def box27696_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram82_right.bind (run row27696Orientation.signs 2 0xb7a8a8b7))).map Grid.toRows)
private def box27696_13_gram98_run0 : Option (Grid 12) := box27696_13_gram98_run0Rows.map Grid.ofRows
private theorem box27696_13_gram98_run0_eq : (box27696_13_gram82_right.bind (run row27696Orientation.signs 2 0xb7a8a8b7)) = box27696_13_gram98_run0 := by decide +kernel

private theorem box27696_13_gram98_run : box27696_13_gram82_right.bind (run row27696Orientation.signs 2 0xb7a8a8b7) = box27696_13_gram98_run0 :=
  box27696_13_gram98_run0_eq

def box27696_13_gram98 : Tree 12 := .close 2 0xb7a8a8b7
private theorem box27696_13_gram98_checked : box27696_13_gram98.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram98_run (by decide +kernel)

def box27696_13_gram82 : Tree 12 := .split 2 0x71868576 7 11 (-68899755570323) box27696_13_gram83 box27696_13_gram98
theorem box27696_13_gram82_checked : box27696_13_gram82.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram82_run box27696_13_gram82_left_eq box27696_13_gram82_right_eq box27696_13_gram83_checked box27696_13_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
