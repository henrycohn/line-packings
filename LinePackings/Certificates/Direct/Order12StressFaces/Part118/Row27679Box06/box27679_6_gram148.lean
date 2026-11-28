module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

/-! # Gram checks for row 27679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_6_gram148_run : box27679_6_gram72_right.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram72_right :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram72_right

private def box27679_6_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram72_right 0 0 1 7 (-60198106232490) false).map Grid.toRows)
private def box27679_6_gram148_left : Option (Grid 12) := box27679_6_gram148_leftRows.map Grid.ofRows
private theorem box27679_6_gram148_left_eq : splitChild? row27679Orientation.signs box27679_6_gram72_right 0 0 1 7 (-60198106232490) false = box27679_6_gram148_left := by decide +kernel

private def box27679_6_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram72_right 0 0 1 7 (-60198106232490) true).map Grid.toRows)
private def box27679_6_gram148_right : Option (Grid 12) := box27679_6_gram148_rightRows.map Grid.ofRows
private theorem box27679_6_gram148_right_eq : splitChild? row27679Orientation.signs box27679_6_gram72_right 0 0 1 7 (-60198106232490) true = box27679_6_gram148_right := by decide +kernel

private theorem box27679_6_gram149_run : box27679_6_gram148_left.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram148_left :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram148_left

private def box27679_6_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram148_left 0 0 3 4 (186234353469029) false).map Grid.toRows)
private def box27679_6_gram149_left : Option (Grid 12) := box27679_6_gram149_leftRows.map Grid.ofRows
private theorem box27679_6_gram149_left_eq : splitChild? row27679Orientation.signs box27679_6_gram148_left 0 0 3 4 (186234353469029) false = box27679_6_gram149_left := by decide +kernel

private def box27679_6_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram148_left 0 0 3 4 (186234353469029) true).map Grid.toRows)
private def box27679_6_gram149_right : Option (Grid 12) := box27679_6_gram149_rightRows.map Grid.ofRows
private theorem box27679_6_gram149_right_eq : splitChild? row27679Orientation.signs box27679_6_gram148_left 0 0 3 4 (186234353469029) true = box27679_6_gram149_right := by decide +kernel

private theorem box27679_6_gram150_run : box27679_6_gram149_left.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram149_left :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram149_left

private def box27679_6_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram149_left 0 0 1 7 (-80265105305746) false).map Grid.toRows)
private def box27679_6_gram150_left : Option (Grid 12) := box27679_6_gram150_leftRows.map Grid.ofRows
private theorem box27679_6_gram150_left_eq : splitChild? row27679Orientation.signs box27679_6_gram149_left 0 0 1 7 (-80265105305746) false = box27679_6_gram150_left := by decide +kernel

private def box27679_6_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram149_left 0 0 1 7 (-80265105305746) true).map Grid.toRows)
private def box27679_6_gram150_right : Option (Grid 12) := box27679_6_gram150_rightRows.map Grid.ofRows
private theorem box27679_6_gram150_right_eq : splitChild? row27679Orientation.signs box27679_6_gram149_left 0 0 1 7 (-80265105305746) true = box27679_6_gram150_right := by decide +kernel

private theorem box27679_6_gram151_run : box27679_6_gram150_left.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram150_left :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram150_left

private def box27679_6_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram150_left 0 0 3 4 (176164562960022) false).map Grid.toRows)
private def box27679_6_gram151_left : Option (Grid 12) := box27679_6_gram151_leftRows.map Grid.ofRows
private theorem box27679_6_gram151_left_eq : splitChild? row27679Orientation.signs box27679_6_gram150_left 0 0 3 4 (176164562960022) false = box27679_6_gram151_left := by decide +kernel

private def box27679_6_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram150_left 0 0 3 4 (176164562960022) true).map Grid.toRows)
private def box27679_6_gram151_right : Option (Grid 12) := box27679_6_gram151_rightRows.map Grid.ofRows
private theorem box27679_6_gram151_right_eq : splitChild? row27679Orientation.signs box27679_6_gram150_left 0 0 3 4 (176164562960022) true = box27679_6_gram151_right := by decide +kernel

private def box27679_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram151_left.bind (run row27679Orientation.signs 12 0xb740b084b193914084308193984391439043804370414031))).map Grid.toRows)
private def box27679_6_gram152_run0 : Option (Grid 12) := box27679_6_gram152_run0Rows.map Grid.ofRows
private theorem box27679_6_gram152_run0_eq : (box27679_6_gram151_left.bind (run row27679Orientation.signs 12 0xb740b084b193914084308193984391439043804370414031)) = box27679_6_gram152_run0 := by decide +kernel

private theorem box27679_6_gram152_run : box27679_6_gram151_left.bind (run row27679Orientation.signs 12 0xb740b084b193914084308193984391439043804370414031) = box27679_6_gram152_run0 :=
  box27679_6_gram152_run0_eq

private def box27679_6_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram152_run0 0 0 1 7 (-90298604842374) false).map Grid.toRows)
private def box27679_6_gram152_left : Option (Grid 12) := box27679_6_gram152_leftRows.map Grid.ofRows
private theorem box27679_6_gram152_left_eq : splitChild? row27679Orientation.signs box27679_6_gram152_run0 0 0 1 7 (-90298604842374) false = box27679_6_gram152_left := by decide +kernel

private def box27679_6_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram152_run0 0 0 1 7 (-90298604842374) true).map Grid.toRows)
private def box27679_6_gram152_right : Option (Grid 12) := box27679_6_gram152_rightRows.map Grid.ofRows
private theorem box27679_6_gram152_right_eq : splitChild? row27679Orientation.signs box27679_6_gram152_run0 0 0 1 7 (-90298604842374) true = box27679_6_gram152_right := by decide +kernel

private def box27679_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram152_left.bind (run row27679Orientation.signs 32 0x75bab781b571b490b19075bab084b781b571b490b19075bab084b571b49075bab781b571b19075bab084b571b490b19075bab084b571b49075bab57175bab571b781b190b08475637632b4903270b0847031b490b184b0848473b543547173417041b490))).map Grid.toRows)
private def box27679_6_gram153_run0 : Option (Grid 12) := box27679_6_gram153_run0Rows.map Grid.ofRows
private theorem box27679_6_gram153_run0_eq : (box27679_6_gram152_left.bind (run row27679Orientation.signs 32 0x75bab781b571b490b19075bab084b781b571b490b19075bab084b571b49075bab781b571b19075bab084b571b490b19075bab084b571b49075bab57175bab571b781b190b08475637632b4903270b0847031b490b184b0848473b543547173417041b490)) = box27679_6_gram153_run0 := by decide +kernel

private def box27679_6_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram153_run0.bind (run row27679Orientation.signs 18 0x75bab781b571b490b19075bab084b781b571b490b19075bab084b571b49075bab781b571))).map Grid.toRows)
private def box27679_6_gram153_run32 : Option (Grid 12) := box27679_6_gram153_run32Rows.map Grid.ofRows
private theorem box27679_6_gram153_run32_eq : (box27679_6_gram153_run0.bind (run row27679Orientation.signs 18 0x75bab781b571b490b19075bab084b781b571b490b19075bab084b571b49075bab781b571)) = box27679_6_gram153_run32 := by decide +kernel

private theorem box27679_6_gram153_run : box27679_6_gram152_left.bind (run row27679Orientation.signs 50 0x75bab781b571b490b19075bab084b781b571b490b19075bab084b571b49075bab781b571b19075bab084b571b490b19075bab084b571b49075bab57175bab571b781b190b08475637632b4903270b0847031b490b184b0848473b543547173417041b490) = box27679_6_gram153_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x75bab781b571b490b19075bab084b781b571b490b19075bab084b571b49075bab781b571b19075bab084b571b490b19075bab084b571b49075bab57175bab571b781b190b08475637632b4903270b0847031b490b184b0848473b543547173417041b490 box27679_6_gram153_run0_eq (box27679_6_gram153_run32_eq)

private def box27679_6_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram153_run32 0 0 3 4 (171129667705519) false).map Grid.toRows)
private def box27679_6_gram153_left : Option (Grid 12) := box27679_6_gram153_leftRows.map Grid.ofRows
private theorem box27679_6_gram153_left_eq : splitChild? row27679Orientation.signs box27679_6_gram153_run32 0 0 3 4 (171129667705519) false = box27679_6_gram153_left := by decide +kernel

private def box27679_6_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram153_run32 0 0 3 4 (171129667705519) true).map Grid.toRows)
private def box27679_6_gram153_right : Option (Grid 12) := box27679_6_gram153_rightRows.map Grid.ofRows
private theorem box27679_6_gram153_right_eq : splitChild? row27679Orientation.signs box27679_6_gram153_run32 0 0 3 4 (171129667705519) true = box27679_6_gram153_right := by decide +kernel

private def box27679_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram153_left.bind (run row27679Orientation.signs 31 0x71bab1a7a17575325371b790b19075ba75965296b08452737632b57195719741b790b490b19092703270974075bab0848473914390438043b57170414031))).map Grid.toRows)
private def box27679_6_gram154_run0 : Option (Grid 12) := box27679_6_gram154_run0Rows.map Grid.ofRows
private theorem box27679_6_gram154_run0_eq : (box27679_6_gram153_left.bind (run row27679Orientation.signs 31 0x71bab1a7a17575325371b790b19075ba75965296b08452737632b57195719741b790b490b19092703270974075bab0848473914390438043b57170414031)) = box27679_6_gram154_run0 := by decide +kernel

private theorem box27679_6_gram154_run : box27679_6_gram153_left.bind (run row27679Orientation.signs 31 0x71bab1a7a17575325371b790b19075ba75965296b08452737632b57195719741b790b490b19092703270974075bab0848473914390438043b57170414031) = box27679_6_gram154_run0 :=
  box27679_6_gram154_run0_eq

def box27679_6_gram154 : Tree 12 := .close 31 0x71bab1a7a17575325371b790b19075ba75965296b08452737632b57195719741b790b490b19092703270974075bab0848473914390438043b57170414031
private theorem box27679_6_gram154_checked : box27679_6_gram154.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram153_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram154_run (by decide +kernel)

private def box27679_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram153_right.bind (run row27679Orientation.signs 32 0x53727352537175bab5a77596529652737632b781b57195719741b19092703270974075bab784b184b0848193847375639843914390438043b571734170414031))).map Grid.toRows)
private def box27679_6_gram155_run0 : Option (Grid 12) := box27679_6_gram155_run0Rows.map Grid.ofRows
private theorem box27679_6_gram155_run0_eq : (box27679_6_gram153_right.bind (run row27679Orientation.signs 32 0x53727352537175bab5a77596529652737632b781b57195719741b19092703270974075bab784b184b0848193847375639843914390438043b571734170414031)) = box27679_6_gram155_run0 := by decide +kernel

private theorem box27679_6_gram155_run : box27679_6_gram153_right.bind (run row27679Orientation.signs 32 0x53727352537175bab5a77596529652737632b781b57195719741b19092703270974075bab784b184b0848193847375639843914390438043b571734170414031) = box27679_6_gram155_run0 :=
  box27679_6_gram155_run0_eq

def box27679_6_gram155 : Tree 12 := .close 32 0x53727352537175bab5a77596529652737632b781b57195719741b19092703270974075bab784b184b0848193847375639843914390438043b571734170414031
private theorem box27679_6_gram155_checked : box27679_6_gram155.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram153_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram155_run (by decide +kernel)

def box27679_6_gram153 : Tree 12 := .split 50 0x75bab781b571b490b19075bab084b781b571b490b19075bab084b571b49075bab781b571b19075bab084b571b490b19075bab084b571b49075bab57175bab571b781b190b08475637632b4903270b0847031b490b184b0848473b543547173417041b490 3 4 (171129667705519) box27679_6_gram154 box27679_6_gram155
private theorem box27679_6_gram153_checked : box27679_6_gram153.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram152_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram153_run box27679_6_gram153_left_eq box27679_6_gram153_right_eq box27679_6_gram154_checked box27679_6_gram155_checked

private def box27679_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram152_right.bind (run row27679Orientation.signs 32 0x75ba7563b57153415471b19075bab0847563b781b5715341756354715341b490b19075bab0847563b781b57154715341b490b19075bab084b781b5715471b490b19075bab084b781b571b490b19075bab084b781b571b490b19075bab084a132b571217375637632b781b490b1903270b0847031b490a397a387b184b0848473b5435471974173417041b490))).map Grid.toRows)
private def box27679_6_gram156_run0 : Option (Grid 12) := box27679_6_gram156_run0Rows.map Grid.ofRows
private theorem box27679_6_gram156_run0_eq : (box27679_6_gram152_right.bind (run row27679Orientation.signs 32 0x75ba7563b57153415471b19075bab0847563b781b5715341756354715341b490b19075bab0847563b781b57154715341b490b19075bab084b781b5715471b490b19075bab084b781b571b490b19075bab084b781b571b490b19075bab084a132b571217375637632b781b490b1903270b0847031b490a397a387b184b0848473b5435471974173417041b490)) = box27679_6_gram156_run0 := by decide +kernel

private def box27679_6_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram156_run0.bind (run row27679Orientation.signs 32 0x75ba7563b57153415471b19075bab0847563b781b5715341756354715341b490b19075bab0847563b781b57154715341b490b19075bab084b781b5715471b490b19075bab084b781b571b490))).map Grid.toRows)
private def box27679_6_gram156_run32 : Option (Grid 12) := box27679_6_gram156_run32Rows.map Grid.ofRows
private theorem box27679_6_gram156_run32_eq : (box27679_6_gram156_run0.bind (run row27679Orientation.signs 32 0x75ba7563b57153415471b19075bab0847563b781b5715341756354715341b490b19075bab0847563b781b57154715341b490b19075bab084b781b5715471b490b19075bab084b781b571b490)) = box27679_6_gram156_run32 := by decide +kernel

private def box27679_6_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram156_run32.bind (run row27679Orientation.signs 6 0x75ba7563b57153415471b190))).map Grid.toRows)
private def box27679_6_gram156_run64 : Option (Grid 12) := box27679_6_gram156_run64Rows.map Grid.ofRows
private theorem box27679_6_gram156_run64_eq : (box27679_6_gram156_run32.bind (run row27679Orientation.signs 6 0x75ba7563b57153415471b190)) = box27679_6_gram156_run64 := by decide +kernel

private theorem box27679_6_gram156_run : box27679_6_gram152_right.bind (run row27679Orientation.signs 70 0x75ba7563b57153415471b19075bab0847563b781b5715341756354715341b490b19075bab0847563b781b57154715341b490b19075bab084b781b5715471b490b19075bab084b781b571b490b19075bab084b781b571b490b19075bab084a132b571217375637632b781b490b1903270b0847031b490a397a387b184b0848473b5435471974173417041b490) = box27679_6_gram156_run64 :=
  run_from_eq row27679Orientation.signs 32 38 0x75ba7563b57153415471b19075bab0847563b781b5715341756354715341b490b19075bab0847563b781b57154715341b490b19075bab084b781b5715471b490b19075bab084b781b571b490b19075bab084b781b571b490b19075bab084a132b571217375637632b781b490b1903270b0847031b490a397a387b184b0848473b5435471974173417041b490 box27679_6_gram156_run0_eq (run_from_eq row27679Orientation.signs 32 6 0x75ba7563b57153415471b19075bab0847563b781b5715341756354715341b490b19075bab0847563b781b57154715341b490b19075bab084b781b5715471b490b19075bab084b781b571b490 box27679_6_gram156_run32_eq (box27679_6_gram156_run64_eq))

private def box27679_6_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram156_run64 0 0 3 4 (171129667705519) false).map Grid.toRows)
private def box27679_6_gram156_left : Option (Grid 12) := box27679_6_gram156_leftRows.map Grid.ofRows
private theorem box27679_6_gram156_left_eq : splitChild? row27679Orientation.signs box27679_6_gram156_run64 0 0 3 4 (171129667705519) false = box27679_6_gram156_left := by decide +kernel

private def box27679_6_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram156_run64 0 0 3 4 (171129667705519) true).map Grid.toRows)
private def box27679_6_gram156_right : Option (Grid 12) := box27679_6_gram156_rightRows.map Grid.ofRows
private theorem box27679_6_gram156_right_eq : splitChild? row27679Orientation.signs box27679_6_gram156_run64 0 0 3 4 (171129667705519) true = box27679_6_gram156_right := by decide +kernel

private def box27679_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram156_left.bind (run row27679Orientation.signs 32 0x735275a1537175baa18775965296a165a854a6735273b781b57195718571a4715471a321a4b0b190927075ba85a7a8976197a097a087a165b084a6736173217375637632a132b781b571974153419831b490b1903270843075bab084914390438043b57170414031))).map Grid.toRows)
private def box27679_6_gram157_run0 : Option (Grid 12) := box27679_6_gram157_run0Rows.map Grid.ofRows
private theorem box27679_6_gram157_run0_eq : (box27679_6_gram156_left.bind (run row27679Orientation.signs 32 0x735275a1537175baa18775965296a165a854a6735273b781b57195718571a4715471a321a4b0b190927075ba85a7a8976197a097a087a165b084a6736173217375637632a132b781b571974153419831b490b1903270843075bab084914390438043b57170414031)) = box27679_6_gram157_run0 := by decide +kernel

private def box27679_6_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram157_run0.bind (run row27679Orientation.signs 20 0x735275a1537175baa18775965296a165a854a6735273b781b57195718571a4715471a321a4b0b190))).map Grid.toRows)
private def box27679_6_gram157_run32 : Option (Grid 12) := box27679_6_gram157_run32Rows.map Grid.ofRows
private theorem box27679_6_gram157_run32_eq : (box27679_6_gram157_run0.bind (run row27679Orientation.signs 20 0x735275a1537175baa18775965296a165a854a6735273b781b57195718571a4715471a321a4b0b190)) = box27679_6_gram157_run32 := by decide +kernel

private theorem box27679_6_gram157_run : box27679_6_gram156_left.bind (run row27679Orientation.signs 52 0x735275a1537175baa18775965296a165a854a6735273b781b57195718571a4715471a321a4b0b190927075ba85a7a8976197a097a087a165b084a6736173217375637632a132b781b571974153419831b490b1903270843075bab084914390438043b57170414031) = box27679_6_gram157_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0x735275a1537175baa18775965296a165a854a6735273b781b57195718571a4715471a321a4b0b190927075ba85a7a8976197a097a087a165b084a6736173217375637632a132b781b571974153419831b490b1903270843075bab084914390438043b57170414031 box27679_6_gram157_run0_eq (box27679_6_gram157_run32_eq)

def box27679_6_gram157 : Tree 12 := .close 52 0x735275a1537175baa18775965296a165a854a6735273b781b57195718571a4715471a321a4b0b190927075ba85a7a8976197a097a087a165b084a6736173217375637632a132b781b571974153419831b490b1903270843075bab084914390438043b57170414031
private theorem box27679_6_gram157_checked : box27679_6_gram157.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram156_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram157_run (by decide +kernel)

private def box27679_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram156_right.bind (run row27679Orientation.signs 31 0xb1a7a187b7a5a16575a3a873a673617375637632b781b571a371b1903270a387a365a165b0848193a6738473617375639843914390435371734170414031))).map Grid.toRows)
private def box27679_6_gram158_run0 : Option (Grid 12) := box27679_6_gram158_run0Rows.map Grid.ofRows
private theorem box27679_6_gram158_run0_eq : (box27679_6_gram156_right.bind (run row27679Orientation.signs 31 0xb1a7a187b7a5a16575a3a873a673617375637632b781b571a371b1903270a387a365a165b0848193a6738473617375639843914390435371734170414031)) = box27679_6_gram158_run0 := by decide +kernel

private theorem box27679_6_gram158_run : box27679_6_gram156_right.bind (run row27679Orientation.signs 31 0xb1a7a187b7a5a16575a3a873a673617375637632b781b571a371b1903270a387a365a165b0848193a6738473617375639843914390435371734170414031) = box27679_6_gram158_run0 :=
  box27679_6_gram158_run0_eq

def box27679_6_gram158 : Tree 12 := .close 31 0xb1a7a187b7a5a16575a3a873a673617375637632b781b571a371b1903270a387a365a165b0848193a6738473617375639843914390435371734170414031
private theorem box27679_6_gram158_checked : box27679_6_gram158.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram156_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram158_run (by decide +kernel)

def box27679_6_gram156 : Tree 12 := .split 70 0x75ba7563b57153415471b19075bab0847563b781b5715341756354715341b490b19075bab0847563b781b57154715341b490b19075bab084b781b5715471b490b19075bab084b781b571b490b19075bab084b781b571b490b19075bab084a132b571217375637632b781b490b1903270b0847031b490a397a387b184b0848473b5435471974173417041b490 3 4 (171129667705519) box27679_6_gram157 box27679_6_gram158
private theorem box27679_6_gram156_checked : box27679_6_gram156.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram152_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram156_run box27679_6_gram156_left_eq box27679_6_gram156_right_eq box27679_6_gram157_checked box27679_6_gram158_checked

def box27679_6_gram152 : Tree 12 := .split 12 0xb740b084b193914084308193984391439043804370414031 1 7 (-90298604842374) box27679_6_gram153 box27679_6_gram156
private theorem box27679_6_gram152_checked : box27679_6_gram152.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram151_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram152_run box27679_6_gram152_left_eq box27679_6_gram152_right_eq box27679_6_gram153_checked box27679_6_gram156_checked

private def box27679_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram151_right.bind (run row27679Orientation.signs 1 0x4183))).map Grid.toRows)
private def box27679_6_gram159_run0 : Option (Grid 12) := box27679_6_gram159_run0Rows.map Grid.ofRows
private theorem box27679_6_gram159_run0_eq : (box27679_6_gram151_right.bind (run row27679Orientation.signs 1 0x4183)) = box27679_6_gram159_run0 := by decide +kernel

private theorem box27679_6_gram159_run : box27679_6_gram151_right.bind (run row27679Orientation.signs 1 0x4183) = box27679_6_gram159_run0 :=
  box27679_6_gram159_run0_eq

def box27679_6_gram159 : Tree 12 := .close 1 0x4183
private theorem box27679_6_gram159_checked : box27679_6_gram159.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram151_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram159_run (by decide +kernel)

def box27679_6_gram151 : Tree 12 := .split 0 0x0 3 4 (176164562960022) box27679_6_gram152 box27679_6_gram159
private theorem box27679_6_gram151_checked : box27679_6_gram151.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram150_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram151_run box27679_6_gram151_left_eq box27679_6_gram151_right_eq box27679_6_gram152_checked box27679_6_gram159_checked

private def box27679_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram150_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_6_gram160_run0 : Option (Grid 12) := box27679_6_gram160_run0Rows.map Grid.ofRows
private theorem box27679_6_gram160_run0_eq : (box27679_6_gram150_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_6_gram160_run0 := by decide +kernel

private theorem box27679_6_gram160_run : box27679_6_gram150_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_6_gram160_run0 :=
  box27679_6_gram160_run0_eq

private def box27679_6_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram160_run0 0 0 3 4 (176164562960022) false).map Grid.toRows)
private def box27679_6_gram160_left : Option (Grid 12) := box27679_6_gram160_leftRows.map Grid.ofRows
private theorem box27679_6_gram160_left_eq : splitChild? row27679Orientation.signs box27679_6_gram160_run0 0 0 3 4 (176164562960022) false = box27679_6_gram160_left := by decide +kernel

private def box27679_6_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram160_run0 0 0 3 4 (176164562960022) true).map Grid.toRows)
private def box27679_6_gram160_right : Option (Grid 12) := box27679_6_gram160_rightRows.map Grid.ofRows
private theorem box27679_6_gram160_right_eq : splitChild? row27679Orientation.signs box27679_6_gram160_run0 0 0 3 4 (176164562960022) true = box27679_6_gram160_right := by decide +kernel

private def box27679_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram160_left.bind (run row27679Orientation.signs 7 0xb184b19381939843914380434031))).map Grid.toRows)
private def box27679_6_gram161_run0 : Option (Grid 12) := box27679_6_gram161_run0Rows.map Grid.ofRows
private theorem box27679_6_gram161_run0_eq : (box27679_6_gram160_left.bind (run row27679Orientation.signs 7 0xb184b19381939843914380434031)) = box27679_6_gram161_run0 := by decide +kernel

private theorem box27679_6_gram161_run : box27679_6_gram160_left.bind (run row27679Orientation.signs 7 0xb184b19381939843914380434031) = box27679_6_gram161_run0 :=
  box27679_6_gram161_run0_eq

private def box27679_6_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram161_run0 0 0 1 7 (-70231605769118) false).map Grid.toRows)
private def box27679_6_gram161_left : Option (Grid 12) := box27679_6_gram161_leftRows.map Grid.ofRows
private theorem box27679_6_gram161_left_eq : splitChild? row27679Orientation.signs box27679_6_gram161_run0 0 0 1 7 (-70231605769118) false = box27679_6_gram161_left := by decide +kernel

private def box27679_6_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram161_run0 0 0 1 7 (-70231605769118) true).map Grid.toRows)
private def box27679_6_gram161_right : Option (Grid 12) := box27679_6_gram161_rightRows.map Grid.ofRows
private theorem box27679_6_gram161_right_eq : splitChild? row27679Orientation.signs box27679_6_gram161_run0 0 0 1 7 (-70231605769118) true = box27679_6_gram161_right := by decide +kernel

private def box27679_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram161_left.bind (run row27679Orientation.signs 27 0x719661a5a673a371a187a165a673a1737632a82182703270a365a165a673827361732173763270313270a397a3879741734170417031))).map Grid.toRows)
private def box27679_6_gram162_run0 : Option (Grid 12) := box27679_6_gram162_run0Rows.map Grid.ofRows
private theorem box27679_6_gram162_run0_eq : (box27679_6_gram161_left.bind (run row27679Orientation.signs 27 0x719661a5a673a371a187a165a673a1737632a82182703270a365a165a673827361732173763270313270a397a3879741734170417031)) = box27679_6_gram162_run0 := by decide +kernel

private theorem box27679_6_gram162_run : box27679_6_gram161_left.bind (run row27679Orientation.signs 27 0x719661a5a673a371a187a165a673a1737632a82182703270a365a165a673827361732173763270313270a397a3879741734170417031) = box27679_6_gram162_run0 :=
  box27679_6_gram162_run0_eq

def box27679_6_gram162 : Tree 12 := .close 27 0x719661a5a673a371a187a165a673a1737632a82182703270a365a165a673827361732173763270313270a397a3879741734170417031
private theorem box27679_6_gram162_checked : box27679_6_gram162.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram161_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram162_run (by decide +kernel)

private def box27679_6_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram161_right.bind (run row27679Orientation.signs 19 0x7165763275a13210a187a165a6736173217376323270a8b7a397a387b7819741734170417031))).map Grid.toRows)
private def box27679_6_gram163_run0 : Option (Grid 12) := box27679_6_gram163_run0Rows.map Grid.ofRows
private theorem box27679_6_gram163_run0_eq : (box27679_6_gram161_right.bind (run row27679Orientation.signs 19 0x7165763275a13210a187a165a6736173217376323270a8b7a397a387b7819741734170417031)) = box27679_6_gram163_run0 := by decide +kernel

private theorem box27679_6_gram163_run : box27679_6_gram161_right.bind (run row27679Orientation.signs 19 0x7165763275a13210a187a165a6736173217376323270a8b7a397a387b7819741734170417031) = box27679_6_gram163_run0 :=
  box27679_6_gram163_run0_eq

def box27679_6_gram163 : Tree 12 := .close 19 0x7165763275a13210a187a165a6736173217376323270a8b7a397a387b7819741734170417031
private theorem box27679_6_gram163_checked : box27679_6_gram163.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram161_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram163_run (by decide +kernel)

def box27679_6_gram161 : Tree 12 := .split 7 0xb184b19381939843914380434031 1 7 (-70231605769118) box27679_6_gram162 box27679_6_gram163
private theorem box27679_6_gram161_checked : box27679_6_gram161.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram160_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram161_run box27679_6_gram161_left_eq box27679_6_gram161_right_eq box27679_6_gram162_checked box27679_6_gram163_checked

private def box27679_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram160_right.bind (run row27679Orientation.signs 1 0x4183))).map Grid.toRows)
private def box27679_6_gram164_run0 : Option (Grid 12) := box27679_6_gram164_run0Rows.map Grid.ofRows
private theorem box27679_6_gram164_run0_eq : (box27679_6_gram160_right.bind (run row27679Orientation.signs 1 0x4183)) = box27679_6_gram164_run0 := by decide +kernel

private theorem box27679_6_gram164_run : box27679_6_gram160_right.bind (run row27679Orientation.signs 1 0x4183) = box27679_6_gram164_run0 :=
  box27679_6_gram164_run0_eq

def box27679_6_gram164 : Tree 12 := .close 1 0x4183
private theorem box27679_6_gram164_checked : box27679_6_gram164.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram160_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram164_run (by decide +kernel)

def box27679_6_gram160 : Tree 12 := .split 1 0x7341 3 4 (176164562960022) box27679_6_gram161 box27679_6_gram164
private theorem box27679_6_gram160_checked : box27679_6_gram160.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram150_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram160_run box27679_6_gram160_left_eq box27679_6_gram160_right_eq box27679_6_gram161_checked box27679_6_gram164_checked

def box27679_6_gram150 : Tree 12 := .split 0 0x0 1 7 (-80265105305746) box27679_6_gram151 box27679_6_gram160
private theorem box27679_6_gram150_checked : box27679_6_gram150.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram149_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram150_run box27679_6_gram150_left_eq box27679_6_gram150_right_eq box27679_6_gram151_checked box27679_6_gram160_checked

private def box27679_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram149_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_6_gram165_run0 : Option (Grid 12) := box27679_6_gram165_run0Rows.map Grid.ofRows
private theorem box27679_6_gram165_run0_eq : (box27679_6_gram149_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_6_gram165_run0 := by decide +kernel

private theorem box27679_6_gram165_run : box27679_6_gram149_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_6_gram165_run0 :=
  box27679_6_gram165_run0_eq

def box27679_6_gram165 : Tree 12 := .close 1 0x7043
private theorem box27679_6_gram165_checked : box27679_6_gram165.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram149_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram165_run (by decide +kernel)

def box27679_6_gram149 : Tree 12 := .split 0 0x0 3 4 (186234353469029) box27679_6_gram150 box27679_6_gram165
private theorem box27679_6_gram149_checked : box27679_6_gram149.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram148_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram149_run box27679_6_gram149_left_eq box27679_6_gram149_right_eq box27679_6_gram150_checked box27679_6_gram165_checked

private def box27679_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram148_right.bind (run row27679Orientation.signs 5 0x32707032327070317341))).map Grid.toRows)
private def box27679_6_gram166_run0 : Option (Grid 12) := box27679_6_gram166_run0Rows.map Grid.ofRows
private theorem box27679_6_gram166_run0_eq : (box27679_6_gram148_right.bind (run row27679Orientation.signs 5 0x32707032327070317341)) = box27679_6_gram166_run0 := by decide +kernel

private theorem box27679_6_gram166_run : box27679_6_gram148_right.bind (run row27679Orientation.signs 5 0x32707032327070317341) = box27679_6_gram166_run0 :=
  box27679_6_gram166_run0_eq

private def box27679_6_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram166_run0 0 0 1 7 (-40131107159234) false).map Grid.toRows)
private def box27679_6_gram166_left : Option (Grid 12) := box27679_6_gram166_leftRows.map Grid.ofRows
private theorem box27679_6_gram166_left_eq : splitChild? row27679Orientation.signs box27679_6_gram166_run0 0 0 1 7 (-40131107159234) false = box27679_6_gram166_left := by decide +kernel

private def box27679_6_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram166_run0 0 0 1 7 (-40131107159234) true).map Grid.toRows)
private def box27679_6_gram166_right : Option (Grid 12) := box27679_6_gram166_rightRows.map Grid.ofRows
private theorem box27679_6_gram166_right_eq : splitChild? row27679Orientation.signs box27679_6_gram166_run0 0 0 1 7 (-40131107159234) true = box27679_6_gram166_right := by decide +kernel

private def box27679_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram166_left.bind (run row27679Orientation.signs 30 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b781b7419741973121303210b184b19381732173914343717341))).map Grid.toRows)
private def box27679_6_gram167_run0 : Option (Grid 12) := box27679_6_gram167_run0Rows.map Grid.ofRows
private theorem box27679_6_gram167_run0_eq : (box27679_6_gram166_left.bind (run row27679Orientation.signs 30 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b781b7419741973121303210b184b19381732173914343717341)) = box27679_6_gram167_run0 := by decide +kernel

private theorem box27679_6_gram167_run : box27679_6_gram166_left.bind (run row27679Orientation.signs 30 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b781b7419741973121303210b184b19381732173914343717341) = box27679_6_gram167_run0 :=
  box27679_6_gram167_run0_eq

def box27679_6_gram167 : Tree 12 := .close 30 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b781b7419741973121303210b184b19381732173914343717341
private theorem box27679_6_gram167_checked : box27679_6_gram167.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram166_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram167_run (by decide +kernel)

private def box27679_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram166_right.bind (run row27679Orientation.signs 2 0x71837341))).map Grid.toRows)
private def box27679_6_gram168_run0 : Option (Grid 12) := box27679_6_gram168_run0Rows.map Grid.ofRows
private theorem box27679_6_gram168_run0_eq : (box27679_6_gram166_right.bind (run row27679Orientation.signs 2 0x71837341)) = box27679_6_gram168_run0 := by decide +kernel

private theorem box27679_6_gram168_run : box27679_6_gram166_right.bind (run row27679Orientation.signs 2 0x71837341) = box27679_6_gram168_run0 :=
  box27679_6_gram168_run0_eq

def box27679_6_gram168 : Tree 12 := .close 2 0x71837341
private theorem box27679_6_gram168_checked : box27679_6_gram168.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram166_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram168_run (by decide +kernel)

def box27679_6_gram166 : Tree 12 := .split 5 0x32707032327070317341 1 7 (-40131107159234) box27679_6_gram167 box27679_6_gram168
private theorem box27679_6_gram166_checked : box27679_6_gram166.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram148_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram166_run box27679_6_gram166_left_eq box27679_6_gram166_right_eq box27679_6_gram167_checked box27679_6_gram168_checked

def box27679_6_gram148 : Tree 12 := .split 0 0x0 1 7 (-60198106232490) box27679_6_gram149 box27679_6_gram166
theorem box27679_6_gram148_checked : box27679_6_gram148.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram72_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram148_run box27679_6_gram148_left_eq box27679_6_gram148_right_eq box27679_6_gram149_checked box27679_6_gram166_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
