module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_16_gram146_run : box12112_16_gram145_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram145_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram145_left

private def box12112_16_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram145_left 0 0 2 3 (47677021683513) false).map Grid.toRows)
private def box12112_16_gram146_left : Option (Grid 12) := box12112_16_gram146_leftRows.map Grid.ofRows
private theorem box12112_16_gram146_left_eq : splitChild? row12112Orientation.signs box12112_16_gram145_left 0 0 2 3 (47677021683513) false = box12112_16_gram146_left := by decide +kernel

private def box12112_16_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram145_left 0 0 2 3 (47677021683513) true).map Grid.toRows)
private def box12112_16_gram146_right : Option (Grid 12) := box12112_16_gram146_rightRows.map Grid.ofRows
private theorem box12112_16_gram146_right_eq : splitChild? row12112Orientation.signs box12112_16_gram145_left 0 0 2 3 (47677021683513) true = box12112_16_gram146_right := by decide +kernel

private def box12112_16_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram146_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_16_gram147_run0 : Option (Grid 12) := box12112_16_gram147_run0Rows.map Grid.ofRows
private theorem box12112_16_gram147_run0_eq : (box12112_16_gram146_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_16_gram147_run0 := by decide +kernel

private theorem box12112_16_gram147_run : box12112_16_gram146_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_16_gram147_run0 :=
  box12112_16_gram147_run0_eq

private def box12112_16_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram147_run0 0 0 3 6 (-7946248382199) false).map Grid.toRows)
private def box12112_16_gram147_left : Option (Grid 12) := box12112_16_gram147_leftRows.map Grid.ofRows
private theorem box12112_16_gram147_left_eq : splitChild? row12112Orientation.signs box12112_16_gram147_run0 0 0 3 6 (-7946248382199) false = box12112_16_gram147_left := by decide +kernel

private def box12112_16_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram147_run0 0 0 3 6 (-7946248382199) true).map Grid.toRows)
private def box12112_16_gram147_right : Option (Grid 12) := box12112_16_gram147_rightRows.map Grid.ofRows
private theorem box12112_16_gram147_right_eq : splitChild? row12112Orientation.signs box12112_16_gram147_run0 0 0 3 6 (-7946248382199) true = box12112_16_gram147_right := by decide +kernel

private def box12112_16_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram147_left.bind (run row12112Orientation.signs 4 0x8673756376326532))).map Grid.toRows)
private def box12112_16_gram148_run0 : Option (Grid 12) := box12112_16_gram148_run0Rows.map Grid.ofRows
private theorem box12112_16_gram148_run0_eq : (box12112_16_gram147_left.bind (run row12112Orientation.signs 4 0x8673756376326532)) = box12112_16_gram148_run0 := by decide +kernel

private theorem box12112_16_gram148_run : box12112_16_gram147_left.bind (run row12112Orientation.signs 4 0x8673756376326532) = box12112_16_gram148_run0 :=
  box12112_16_gram148_run0_eq

private def box12112_16_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram148_run0 0 0 2 8 (-183840956603774) false).map Grid.toRows)
private def box12112_16_gram148_left : Option (Grid 12) := box12112_16_gram148_leftRows.map Grid.ofRows
private theorem box12112_16_gram148_left_eq : splitChild? row12112Orientation.signs box12112_16_gram148_run0 0 0 2 8 (-183840956603774) false = box12112_16_gram148_left := by decide +kernel

private def box12112_16_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram148_run0 0 0 2 8 (-183840956603774) true).map Grid.toRows)
private def box12112_16_gram148_right : Option (Grid 12) := box12112_16_gram148_rightRows.map Grid.ofRows
private theorem box12112_16_gram148_right_eq : splitChild? row12112Orientation.signs box12112_16_gram148_run0 0 0 2 8 (-183840956603774) true = box12112_16_gram148_right := by decide +kernel

private def box12112_16_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram148_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_16_gram149_run0 : Option (Grid 12) := box12112_16_gram149_run0Rows.map Grid.ofRows
private theorem box12112_16_gram149_run0_eq : (box12112_16_gram148_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_16_gram149_run0 := by decide +kernel

private theorem box12112_16_gram149_run : box12112_16_gram148_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_16_gram149_run0 :=
  box12112_16_gram149_run0_eq

def box12112_16_gram149 : Tree 12 := .close 1 0x8120
private theorem box12112_16_gram149_checked : box12112_16_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram148_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram149_run (by decide +kernel)

private def box12112_16_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram148_right.bind (run row12112Orientation.signs 2 0xa2857285))).map Grid.toRows)
private def box12112_16_gram150_run0 : Option (Grid 12) := box12112_16_gram150_run0Rows.map Grid.ofRows
private theorem box12112_16_gram150_run0_eq : (box12112_16_gram148_right.bind (run row12112Orientation.signs 2 0xa2857285)) = box12112_16_gram150_run0 := by decide +kernel

private theorem box12112_16_gram150_run : box12112_16_gram148_right.bind (run row12112Orientation.signs 2 0xa2857285) = box12112_16_gram150_run0 :=
  box12112_16_gram150_run0_eq

private def box12112_16_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram150_run0 0 0 2 3 (34954028040802) false).map Grid.toRows)
private def box12112_16_gram150_left : Option (Grid 12) := box12112_16_gram150_leftRows.map Grid.ofRows
private theorem box12112_16_gram150_left_eq : splitChild? row12112Orientation.signs box12112_16_gram150_run0 0 0 2 3 (34954028040802) false = box12112_16_gram150_left := by decide +kernel

private def box12112_16_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram150_run0 0 0 2 3 (34954028040802) true).map Grid.toRows)
private def box12112_16_gram150_right : Option (Grid 12) := box12112_16_gram150_rightRows.map Grid.ofRows
private theorem box12112_16_gram150_right_eq : splitChild? row12112Orientation.signs box12112_16_gram150_run0 0 0 2 3 (34954028040802) true = box12112_16_gram150_right := by decide +kernel

private def box12112_16_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram150_left.bind (run row12112Orientation.signs 4 0x7283863292712130))).map Grid.toRows)
private def box12112_16_gram151_run0 : Option (Grid 12) := box12112_16_gram151_run0Rows.map Grid.ofRows
private theorem box12112_16_gram151_run0_eq : (box12112_16_gram150_left.bind (run row12112Orientation.signs 4 0x7283863292712130)) = box12112_16_gram151_run0 := by decide +kernel

private theorem box12112_16_gram151_run : box12112_16_gram150_left.bind (run row12112Orientation.signs 4 0x7283863292712130) = box12112_16_gram151_run0 :=
  box12112_16_gram151_run0_eq

private def box12112_16_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram151_run0 0 0 3 6 (-19883711533846) false).map Grid.toRows)
private def box12112_16_gram151_left : Option (Grid 12) := box12112_16_gram151_leftRows.map Grid.ofRows
private theorem box12112_16_gram151_left_eq : splitChild? row12112Orientation.signs box12112_16_gram151_run0 0 0 3 6 (-19883711533846) false = box12112_16_gram151_left := by decide +kernel

private def box12112_16_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram151_run0 0 0 3 6 (-19883711533846) true).map Grid.toRows)
private def box12112_16_gram151_right : Option (Grid 12) := box12112_16_gram151_rightRows.map Grid.ofRows
private theorem box12112_16_gram151_right_eq : splitChild? row12112Orientation.signs box12112_16_gram151_run0 0 0 3 6 (-19883711533846) true = box12112_16_gram151_right := by decide +kernel

private def box12112_16_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram151_left.bind (run row12112Orientation.signs 3 0x936286326132))).map Grid.toRows)
private def box12112_16_gram152_run0 : Option (Grid 12) := box12112_16_gram152_run0Rows.map Grid.ofRows
private theorem box12112_16_gram152_run0_eq : (box12112_16_gram151_left.bind (run row12112Orientation.signs 3 0x936286326132)) = box12112_16_gram152_run0 := by decide +kernel

private theorem box12112_16_gram152_run : box12112_16_gram151_left.bind (run row12112Orientation.signs 3 0x936286326132) = box12112_16_gram152_run0 :=
  box12112_16_gram152_run0_eq

private def box12112_16_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram152_run0 0 0 2 8 (-172297390731940) false).map Grid.toRows)
private def box12112_16_gram152_left : Option (Grid 12) := box12112_16_gram152_leftRows.map Grid.ofRows
private theorem box12112_16_gram152_left_eq : splitChild? row12112Orientation.signs box12112_16_gram152_run0 0 0 2 8 (-172297390731940) false = box12112_16_gram152_left := by decide +kernel

private def box12112_16_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram152_run0 0 0 2 8 (-172297390731940) true).map Grid.toRows)
private def box12112_16_gram152_right : Option (Grid 12) := box12112_16_gram152_rightRows.map Grid.ofRows
private theorem box12112_16_gram152_right_eq : splitChild? row12112Orientation.signs box12112_16_gram152_run0 0 0 2 8 (-172297390731940) true = box12112_16_gram152_right := by decide +kernel

private def box12112_16_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram152_left.bind (run row12112Orientation.signs 32 0xa253a2435382a342a2514231a32143212130512032104398426351632163a372a17284916491648143616451a2514251a721213032104398a3b761978196b3769176a2857285a8759365a1947163516321638653a7b29582b372a172753265327132849143919271976151206197719692769176a78572857683758372839183b2635382508286328132))).map Grid.toRows)
private def box12112_16_gram153_run0 : Option (Grid 12) := box12112_16_gram153_run0Rows.map Grid.ofRows
private theorem box12112_16_gram153_run0_eq : (box12112_16_gram152_left.bind (run row12112Orientation.signs 32 0xa253a2435382a342a2514231a32143212130512032104398426351632163a372a17284916491648143616451a2514251a721213032104398a3b761978196b3769176a2857285a8759365a1947163516321638653a7b29582b372a172753265327132849143919271976151206197719692769176a78572857683758372839183b2635382508286328132)) = box12112_16_gram153_run0 := by decide +kernel

private def box12112_16_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram153_run0.bind (run row12112Orientation.signs 32 0xa253a2435382a342a2514231a32143212130512032104398426351632163a372a17284916491648143616451a2514251a721213032104398a3b761978196b3769176a2857285a8759365))).map Grid.toRows)
private def box12112_16_gram153_run32 : Option (Grid 12) := box12112_16_gram153_run32Rows.map Grid.ofRows
private theorem box12112_16_gram153_run32_eq : (box12112_16_gram153_run0.bind (run row12112Orientation.signs 32 0xa253a2435382a342a2514231a32143212130512032104398426351632163a372a17284916491648143616451a2514251a721213032104398a3b761978196b3769176a2857285a8759365)) = box12112_16_gram153_run32 := by decide +kernel

private def box12112_16_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram153_run32.bind (run row12112Orientation.signs 5 0xa253a2435382a342a251))).map Grid.toRows)
private def box12112_16_gram153_run64 : Option (Grid 12) := box12112_16_gram153_run64Rows.map Grid.ofRows
private theorem box12112_16_gram153_run64_eq : (box12112_16_gram153_run32.bind (run row12112Orientation.signs 5 0xa253a2435382a342a251)) = box12112_16_gram153_run64 := by decide +kernel

private theorem box12112_16_gram153_run : box12112_16_gram152_left.bind (run row12112Orientation.signs 69 0xa253a2435382a342a2514231a32143212130512032104398426351632163a372a17284916491648143616451a2514251a721213032104398a3b761978196b3769176a2857285a8759365a1947163516321638653a7b29582b372a172753265327132849143919271976151206197719692769176a78572857683758372839183b2635382508286328132) = box12112_16_gram153_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0xa253a2435382a342a2514231a32143212130512032104398426351632163a372a17284916491648143616451a2514251a721213032104398a3b761978196b3769176a2857285a8759365a1947163516321638653a7b29582b372a172753265327132849143919271976151206197719692769176a78572857683758372839183b2635382508286328132 box12112_16_gram153_run0_eq (run_from_eq row12112Orientation.signs 32 5 0xa253a2435382a342a2514231a32143212130512032104398426351632163a372a17284916491648143616451a2514251a721213032104398a3b761978196b3769176a2857285a8759365 box12112_16_gram153_run32_eq (box12112_16_gram153_run64_eq))

def box12112_16_gram153 : Tree 12 := .close 69 0xa253a2435382a342a2514231a32143212130512032104398426351632163a372a17284916491648143616451a2514251a721213032104398a3b761978196b3769176a2857285a8759365a1947163516321638653a7b29582b372a172753265327132849143919271976151206197719692769176a78572857683758372839183b2635382508286328132
private theorem box12112_16_gram153_checked : box12112_16_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram152_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram153_run (by decide +kernel)

private def box12112_16_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram152_right.bind (run row12112Orientation.signs 4 0x9172928672855082))).map Grid.toRows)
private def box12112_16_gram154_run0 : Option (Grid 12) := box12112_16_gram154_run0Rows.map Grid.ofRows
private theorem box12112_16_gram154_run0_eq : (box12112_16_gram152_right.bind (run row12112Orientation.signs 4 0x9172928672855082)) = box12112_16_gram154_run0 := by decide +kernel

private theorem box12112_16_gram154_run : box12112_16_gram152_right.bind (run row12112Orientation.signs 4 0x9172928672855082) = box12112_16_gram154_run0 :=
  box12112_16_gram154_run0_eq

private def box12112_16_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram154_run0 0 0 2 3 (28592531219447) false).map Grid.toRows)
private def box12112_16_gram154_left : Option (Grid 12) := box12112_16_gram154_leftRows.map Grid.ofRows
private theorem box12112_16_gram154_left_eq : splitChild? row12112Orientation.signs box12112_16_gram154_run0 0 0 2 3 (28592531219447) false = box12112_16_gram154_left := by decide +kernel

private def box12112_16_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram154_run0 0 0 2 3 (28592531219447) true).map Grid.toRows)
private def box12112_16_gram154_right : Option (Grid 12) := box12112_16_gram154_rightRows.map Grid.ofRows
private theorem box12112_16_gram154_right_eq : splitChild? row12112Orientation.signs box12112_16_gram154_run0 0 0 2 3 (28592531219447) true = box12112_16_gram154_right := by decide +kernel

private def box12112_16_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram154_left.bind (run row12112Orientation.signs 19 0xb376728595827632753271327285753292719286728572838652753265327132513280322130))).map Grid.toRows)
private def box12112_16_gram155_run0 : Option (Grid 12) := box12112_16_gram155_run0Rows.map Grid.ofRows
private theorem box12112_16_gram155_run0_eq : (box12112_16_gram154_left.bind (run row12112Orientation.signs 19 0xb376728595827632753271327285753292719286728572838652753265327132513280322130)) = box12112_16_gram155_run0 := by decide +kernel

private theorem box12112_16_gram155_run : box12112_16_gram154_left.bind (run row12112Orientation.signs 19 0xb376728595827632753271327285753292719286728572838652753265327132513280322130) = box12112_16_gram155_run0 :=
  box12112_16_gram155_run0_eq

private def box12112_16_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram155_run0 0 0 3 6 (-25852443109669) false).map Grid.toRows)
private def box12112_16_gram155_left : Option (Grid 12) := box12112_16_gram155_leftRows.map Grid.ofRows
private theorem box12112_16_gram155_left_eq : splitChild? row12112Orientation.signs box12112_16_gram155_run0 0 0 3 6 (-25852443109669) false = box12112_16_gram155_left := by decide +kernel

private def box12112_16_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram155_run0 0 0 3 6 (-25852443109669) true).map Grid.toRows)
private def box12112_16_gram155_right : Option (Grid 12) := box12112_16_gram155_rightRows.map Grid.ofRows
private theorem box12112_16_gram155_right_eq : splitChild? row12112Orientation.signs box12112_16_gram155_run0 0 0 3 6 (-25852443109669) true = box12112_16_gram155_right := by decide +kernel

private def box12112_16_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram155_left.bind (run row12112Orientation.signs 32 0x614343b2b3724251432154bab4a5b5635463b26342635163b372b4324361648043104210439861979783b2632163b37240819365b26381639582b3728491927140314398619791769783b2638163b3726197917693659783b2639582927161979286b37691769365768386327632653261326032))).map Grid.toRows)
private def box12112_16_gram156_run0 : Option (Grid 12) := box12112_16_gram156_run0Rows.map Grid.ofRows
private theorem box12112_16_gram156_run0_eq : (box12112_16_gram155_left.bind (run row12112Orientation.signs 32 0x614343b2b3724251432154bab4a5b5635463b26342635163b372b4324361648043104210439861979783b2632163b37240819365b26381639582b3728491927140314398619791769783b2638163b3726197917693659783b2639582927161979286b37691769365768386327632653261326032)) = box12112_16_gram156_run0 := by decide +kernel

private def box12112_16_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram156_run0.bind (run row12112Orientation.signs 26 0x614343b2b3724251432154bab4a5b5635463b26342635163b372b4324361648043104210439861979783b2632163b37240819365))).map Grid.toRows)
private def box12112_16_gram156_run32 : Option (Grid 12) := box12112_16_gram156_run32Rows.map Grid.ofRows
private theorem box12112_16_gram156_run32_eq : (box12112_16_gram156_run0.bind (run row12112Orientation.signs 26 0x614343b2b3724251432154bab4a5b5635463b26342635163b372b4324361648043104210439861979783b2632163b37240819365)) = box12112_16_gram156_run32 := by decide +kernel

private theorem box12112_16_gram156_run : box12112_16_gram155_left.bind (run row12112Orientation.signs 58 0x614343b2b3724251432154bab4a5b5635463b26342635163b372b4324361648043104210439861979783b2632163b37240819365b26381639582b3728491927140314398619791769783b2638163b3726197917693659783b2639582927161979286b37691769365768386327632653261326032) = box12112_16_gram156_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x614343b2b3724251432154bab4a5b5635463b26342635163b372b4324361648043104210439861979783b2632163b37240819365b26381639582b3728491927140314398619791769783b2638163b3726197917693659783b2639582927161979286b37691769365768386327632653261326032 box12112_16_gram156_run0_eq (box12112_16_gram156_run32_eq)

def box12112_16_gram156 : Tree 12 := .close 58 0x614343b2b3724251432154bab4a5b5635463b26342635163b372b4324361648043104210439861979783b2632163b37240819365b26381639582b3728491927140314398619791769783b2638163b3726197917693659783b2639582927161979286b37691769365768386327632653261326032
private theorem box12112_16_gram156_checked : box12112_16_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram155_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram156_run (by decide +kernel)

private def box12112_16_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram155_right.bind (run row12112Orientation.signs 32 0xa2b3a253a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285a194b863b563b263b16381635163b372b13261979176a8b5b863b563b263b163b372b263b3727032b263b372b263506286527632653261326032))).map Grid.toRows)
private def box12112_16_gram157_run0 : Option (Grid 12) := box12112_16_gram157_run0Rows.map Grid.ofRows
private theorem box12112_16_gram157_run0_eq : (box12112_16_gram155_right.bind (run row12112Orientation.signs 32 0xa2b3a253a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285a194b863b563b263b16381635163b372b13261979176a8b5b863b563b263b163b372b263b3727032b263b372b263506286527632653261326032)) = box12112_16_gram157_run0 := by decide +kernel

private def box12112_16_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram157_run0.bind (run row12112Orientation.signs 22 0xa2b3a253a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721))).map Grid.toRows)
private def box12112_16_gram157_run32 : Option (Grid 12) := box12112_16_gram157_run32Rows.map Grid.ofRows
private theorem box12112_16_gram157_run32_eq : (box12112_16_gram157_run0.bind (run row12112Orientation.signs 22 0xa2b3a253a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721)) = box12112_16_gram157_run32 := by decide +kernel

private theorem box12112_16_gram157_run : box12112_16_gram155_right.bind (run row12112Orientation.signs 54 0xa2b3a253a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285a194b863b563b263b16381635163b372b13261979176a8b5b863b563b263b163b372b263b3727032b263b372b263506286527632653261326032) = box12112_16_gram157_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xa2b3a253a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285a194b863b563b263b16381635163b372b13261979176a8b5b863b563b263b163b372b263b3727032b263b372b263506286527632653261326032 box12112_16_gram157_run0_eq (box12112_16_gram157_run32_eq)

def box12112_16_gram157 : Tree 12 := .close 54 0xa2b3a253a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b563b263b063b372a172b132b032b871a051a721a8b5b1a5a285a194b863b563b263b16381635163b372b13261979176a8b5b863b563b263b163b372b263b3727032b263b372b263506286527632653261326032
private theorem box12112_16_gram157_checked : box12112_16_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram155_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram157_run (by decide +kernel)

def box12112_16_gram155 : Tree 12 := .split 19 0xb376728595827632753271327285753292719286728572838652753265327132513280322130 3 6 (-25852443109669) box12112_16_gram156 box12112_16_gram157
private theorem box12112_16_gram155_checked : box12112_16_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram154_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram155_run box12112_16_gram155_left_eq box12112_16_gram155_right_eq box12112_16_gram156_checked box12112_16_gram157_checked

private def box12112_16_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram154_right.bind (run row12112Orientation.signs 13 0x3160619881969183936286528632653281326132603292712130))).map Grid.toRows)
private def box12112_16_gram158_run0 : Option (Grid 12) := box12112_16_gram158_run0Rows.map Grid.ofRows
private theorem box12112_16_gram158_run0_eq : (box12112_16_gram154_right.bind (run row12112Orientation.signs 13 0x3160619881969183936286528632653281326132603292712130)) = box12112_16_gram158_run0 := by decide +kernel

private theorem box12112_16_gram158_run : box12112_16_gram154_right.bind (run row12112Orientation.signs 13 0x3160619881969183936286528632653281326132603292712130) = box12112_16_gram158_run0 :=
  box12112_16_gram158_run0_eq

def box12112_16_gram158 : Tree 12 := .close 13 0x3160619881969183936286528632653281326132603292712130
private theorem box12112_16_gram158_checked : box12112_16_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram154_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram158_run (by decide +kernel)

def box12112_16_gram154 : Tree 12 := .split 4 0x9172928672855082 2 3 (28592531219447) box12112_16_gram155 box12112_16_gram158
private theorem box12112_16_gram154_checked : box12112_16_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram152_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram154_run box12112_16_gram154_left_eq box12112_16_gram154_right_eq box12112_16_gram155_checked box12112_16_gram158_checked

def box12112_16_gram152 : Tree 12 := .split 3 0x936286326132 2 8 (-172297390731940) box12112_16_gram153 box12112_16_gram154
private theorem box12112_16_gram152_checked : box12112_16_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram151_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram152_run box12112_16_gram152_left_eq box12112_16_gram152_right_eq box12112_16_gram153_checked box12112_16_gram154_checked

private def box12112_16_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram151_right.bind (run row12112Orientation.signs 4 0x7683936265326132))).map Grid.toRows)
private def box12112_16_gram159_run0 : Option (Grid 12) := box12112_16_gram159_run0Rows.map Grid.ofRows
private theorem box12112_16_gram159_run0_eq : (box12112_16_gram151_right.bind (run row12112Orientation.signs 4 0x7683936265326132)) = box12112_16_gram159_run0 := by decide +kernel

private theorem box12112_16_gram159_run : box12112_16_gram151_right.bind (run row12112Orientation.signs 4 0x7683936265326132) = box12112_16_gram159_run0 :=
  box12112_16_gram159_run0_eq

private def box12112_16_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram159_run0 0 0 2 8 (-172297390731940) false).map Grid.toRows)
private def box12112_16_gram159_left : Option (Grid 12) := box12112_16_gram159_leftRows.map Grid.ofRows
private theorem box12112_16_gram159_left_eq : splitChild? row12112Orientation.signs box12112_16_gram159_run0 0 0 2 8 (-172297390731940) false = box12112_16_gram159_left := by decide +kernel

private def box12112_16_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram159_run0 0 0 2 8 (-172297390731940) true).map Grid.toRows)
private def box12112_16_gram159_right : Option (Grid 12) := box12112_16_gram159_rightRows.map Grid.ofRows
private theorem box12112_16_gram159_right_eq : splitChild? row12112Orientation.signs box12112_16_gram159_run0 0 0 2 8 (-172297390731940) true = box12112_16_gram159_right := by decide +kernel

private def box12112_16_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram159_left.bind (run row12112Orientation.signs 32 0x51baa1b6b1a4a194b483b863b563b163a163a653b372a372b1724381a251a941a721a3218490a320a3b76197a2857285a875906597839183b26351632163a172763275328132713240819071a251a051405190316031a7216197b38781969586a2857285a8759365b165a194b863816351632163b372a1727532653271327032849151206197b38795869176a78572857683758372839183865353825082b862863281328032))).map Grid.toRows)
private def box12112_16_gram160_run0 : Option (Grid 12) := box12112_16_gram160_run0Rows.map Grid.ofRows
private theorem box12112_16_gram160_run0_eq : (box12112_16_gram159_left.bind (run row12112Orientation.signs 32 0x51baa1b6b1a4a194b483b863b563b163a163a653b372a372b1724381a251a941a721a3218490a320a3b76197a2857285a875906597839183b26351632163a172763275328132713240819071a251a051405190316031a7216197b38781969586a2857285a8759365b165a194b863816351632163b372a1727532653271327032849151206197b38795869176a78572857683758372839183865353825082b862863281328032)) = box12112_16_gram160_run0 := by decide +kernel

private def box12112_16_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram160_run0.bind (run row12112Orientation.signs 32 0x51baa1b6b1a4a194b483b863b563b163a163a653b372a372b1724381a251a941a721a3218490a320a3b76197a2857285a875906597839183b26351632163a172763275328132713240819071a251a051405190316031a7216197b38781969586a2857285a875))).map Grid.toRows)
private def box12112_16_gram160_run32 : Option (Grid 12) := box12112_16_gram160_run32Rows.map Grid.ofRows
private theorem box12112_16_gram160_run32_eq : (box12112_16_gram160_run0.bind (run row12112Orientation.signs 32 0x51baa1b6b1a4a194b483b863b563b163a163a653b372a372b1724381a251a941a721a3218490a320a3b76197a2857285a875906597839183b26351632163a172763275328132713240819071a251a051405190316031a7216197b38781969586a2857285a875)) = box12112_16_gram160_run32 := by decide +kernel

private def box12112_16_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram160_run32.bind (run row12112Orientation.signs 19 0x51baa1b6b1a4a194b483b863b563b163a163a653b372a372b1724381a251a941a721a3218490))).map Grid.toRows)
private def box12112_16_gram160_run64 : Option (Grid 12) := box12112_16_gram160_run64Rows.map Grid.ofRows
private theorem box12112_16_gram160_run64_eq : (box12112_16_gram160_run32.bind (run row12112Orientation.signs 19 0x51baa1b6b1a4a194b483b863b563b163a163a653b372a372b1724381a251a941a721a3218490)) = box12112_16_gram160_run64 := by decide +kernel

private theorem box12112_16_gram160_run : box12112_16_gram159_left.bind (run row12112Orientation.signs 83 0x51baa1b6b1a4a194b483b863b563b163a163a653b372a372b1724381a251a941a721a3218490a320a3b76197a2857285a875906597839183b26351632163a172763275328132713240819071a251a051405190316031a7216197b38781969586a2857285a8759365b165a194b863816351632163b372a1727532653271327032849151206197b38795869176a78572857683758372839183865353825082b862863281328032) = box12112_16_gram160_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0x51baa1b6b1a4a194b483b863b563b163a163a653b372a372b1724381a251a941a721a3218490a320a3b76197a2857285a875906597839183b26351632163a172763275328132713240819071a251a051405190316031a7216197b38781969586a2857285a8759365b165a194b863816351632163b372a1727532653271327032849151206197b38795869176a78572857683758372839183865353825082b862863281328032 box12112_16_gram160_run0_eq (run_from_eq row12112Orientation.signs 32 19 0x51baa1b6b1a4a194b483b863b563b163a163a653b372a372b1724381a251a941a721a3218490a320a3b76197a2857285a875906597839183b26351632163a172763275328132713240819071a251a051405190316031a7216197b38781969586a2857285a875 box12112_16_gram160_run32_eq (box12112_16_gram160_run64_eq))

def box12112_16_gram160 : Tree 12 := .close 83 0x51baa1b6b1a4a194b483b863b563b163a163a653b372a372b1724381a251a941a721a3218490a320a3b76197a2857285a875906597839183b26351632163a172763275328132713240819071a251a051405190316031a7216197b38781969586a2857285a8759365b165a194b863816351632163b372a1727532653271327032849151206197b38795869176a78572857683758372839183865353825082b862863281328032
private theorem box12112_16_gram160_checked : box12112_16_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram159_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram160_run (by decide +kernel)

private def box12112_16_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram159_right.bind (run row12112Orientation.signs 9 0xb37676327285753272857532928650828652))).map Grid.toRows)
private def box12112_16_gram161_run0 : Option (Grid 12) := box12112_16_gram161_run0Rows.map Grid.ofRows
private theorem box12112_16_gram161_run0_eq : (box12112_16_gram159_right.bind (run row12112Orientation.signs 9 0xb37676327285753272857532928650828652)) = box12112_16_gram161_run0 := by decide +kernel

private theorem box12112_16_gram161_run : box12112_16_gram159_right.bind (run row12112Orientation.signs 9 0xb37676327285753272857532928650828652) = box12112_16_gram161_run0 :=
  box12112_16_gram161_run0_eq

private def box12112_16_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram161_run0 0 0 2 3 (28592531219447) false).map Grid.toRows)
private def box12112_16_gram161_left : Option (Grid 12) := box12112_16_gram161_leftRows.map Grid.ofRows
private theorem box12112_16_gram161_left_eq : splitChild? row12112Orientation.signs box12112_16_gram161_run0 0 0 2 3 (28592531219447) false = box12112_16_gram161_left := by decide +kernel

private def box12112_16_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram161_run0 0 0 2 3 (28592531219447) true).map Grid.toRows)
private def box12112_16_gram161_right : Option (Grid 12) := box12112_16_gram161_rightRows.map Grid.ofRows
private theorem box12112_16_gram161_right_eq : splitChild? row12112Orientation.signs box12112_16_gram161_run0 0 0 2 3 (28592531219447) true = box12112_16_gram161_right := by decide +kernel

private def box12112_16_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram161_left.bind (run row12112Orientation.signs 32 0x63416431432142964365645142516450431054bab563b372b432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b372b263b372421092867285b2635163506286527532653271326132513260322130))).map Grid.toRows)
private def box12112_16_gram162_run0 : Option (Grid 12) := box12112_16_gram162_run0Rows.map Grid.ofRows
private theorem box12112_16_gram162_run0_eq : (box12112_16_gram161_left.bind (run row12112Orientation.signs 32 0x63416431432142964365645142516450431054bab563b372b432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b372b263b372421092867285b2635163506286527532653271326132513260322130)) = box12112_16_gram162_run0 := by decide +kernel

private def box12112_16_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram162_run0.bind (run row12112Orientation.signs 14 0x63416431432142964365645142516450431054bab563b372b4329271))).map Grid.toRows)
private def box12112_16_gram162_run32 : Option (Grid 12) := box12112_16_gram162_run32Rows.map Grid.ofRows
private theorem box12112_16_gram162_run32_eq : (box12112_16_gram162_run0.bind (run row12112Orientation.signs 14 0x63416431432142964365645142516450431054bab563b372b4329271)) = box12112_16_gram162_run32 := by decide +kernel

private theorem box12112_16_gram162_run : box12112_16_gram161_left.bind (run row12112Orientation.signs 46 0x63416431432142964365645142516450431054bab563b372b432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b372b263b372421092867285b2635163506286527532653271326132513260322130) = box12112_16_gram162_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x63416431432142964365645142516450431054bab563b372b432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b372b263b372421092867285b2635163506286527532653271326132513260322130 box12112_16_gram162_run0_eq (box12112_16_gram162_run32_eq)

def box12112_16_gram162 : Tree 12 := .close 46 0x63416431432142964365645142516450431054bab563b372b432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b372b263b372421092867285b2635163506286527532653271326132513260322130
private theorem box12112_16_gram162_checked : box12112_16_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram161_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram162_run (by decide +kernel)

private def box12112_16_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram161_right.bind (run row12112Orientation.signs 17 0x86418621619881968691849161988196918393628652863265328132613292712130))).map Grid.toRows)
private def box12112_16_gram163_run0 : Option (Grid 12) := box12112_16_gram163_run0Rows.map Grid.ofRows
private theorem box12112_16_gram163_run0_eq : (box12112_16_gram161_right.bind (run row12112Orientation.signs 17 0x86418621619881968691849161988196918393628652863265328132613292712130)) = box12112_16_gram163_run0 := by decide +kernel

private theorem box12112_16_gram163_run : box12112_16_gram161_right.bind (run row12112Orientation.signs 17 0x86418621619881968691849161988196918393628652863265328132613292712130) = box12112_16_gram163_run0 :=
  box12112_16_gram163_run0_eq

def box12112_16_gram163 : Tree 12 := .close 17 0x86418621619881968691849161988196918393628652863265328132613292712130
private theorem box12112_16_gram163_checked : box12112_16_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram161_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram163_run (by decide +kernel)

def box12112_16_gram161 : Tree 12 := .split 9 0xb37676327285753272857532928650828652 2 3 (28592531219447) box12112_16_gram162 box12112_16_gram163
private theorem box12112_16_gram161_checked : box12112_16_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram159_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram161_run box12112_16_gram161_left_eq box12112_16_gram161_right_eq box12112_16_gram162_checked box12112_16_gram163_checked

def box12112_16_gram159 : Tree 12 := .split 4 0x7683936265326132 2 8 (-172297390731940) box12112_16_gram160 box12112_16_gram161
private theorem box12112_16_gram159_checked : box12112_16_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram151_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram159_run box12112_16_gram159_left_eq box12112_16_gram159_right_eq box12112_16_gram160_checked box12112_16_gram161_checked

def box12112_16_gram151 : Tree 12 := .split 4 0x7283863292712130 3 6 (-19883711533846) box12112_16_gram152 box12112_16_gram159
private theorem box12112_16_gram151_checked : box12112_16_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram150_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram151_run box12112_16_gram151_left_eq box12112_16_gram151_right_eq box12112_16_gram152_checked box12112_16_gram159_checked

private def box12112_16_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram150_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130))).map Grid.toRows)
private def box12112_16_gram164_run0 : Option (Grid 12) := box12112_16_gram164_run0Rows.map Grid.ofRows
private theorem box12112_16_gram164_run0_eq : (box12112_16_gram150_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130)) = box12112_16_gram164_run0 := by decide +kernel

private theorem box12112_16_gram164_run : box12112_16_gram150_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130) = box12112_16_gram164_run0 :=
  box12112_16_gram164_run0_eq

def box12112_16_gram164 : Tree 12 := .close 9 0x619881969183936286328132613292712130
private theorem box12112_16_gram164_checked : box12112_16_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram150_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram164_run (by decide +kernel)

def box12112_16_gram150 : Tree 12 := .split 2 0xa2857285 2 3 (34954028040802) box12112_16_gram151 box12112_16_gram164
private theorem box12112_16_gram150_checked : box12112_16_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram148_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram150_run box12112_16_gram150_left_eq box12112_16_gram150_right_eq box12112_16_gram151_checked box12112_16_gram164_checked

def box12112_16_gram148 : Tree 12 := .split 4 0x8673756376326532 2 8 (-183840956603774) box12112_16_gram149 box12112_16_gram150
private theorem box12112_16_gram148_checked : box12112_16_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram147_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram148_run box12112_16_gram148_left_eq box12112_16_gram148_right_eq box12112_16_gram149_checked box12112_16_gram150_checked

private def box12112_16_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram147_right.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
private def box12112_16_gram165_run0 : Option (Grid 12) := box12112_16_gram165_run0Rows.map Grid.ofRows
private theorem box12112_16_gram165_run0_eq : (box12112_16_gram147_right.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_16_gram165_run0 := by decide +kernel

private theorem box12112_16_gram165_run : box12112_16_gram147_right.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_16_gram165_run0 :=
  box12112_16_gram165_run0_eq

private def box12112_16_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram165_run0 0 0 2 8 (-183840956603774) false).map Grid.toRows)
private def box12112_16_gram165_left : Option (Grid 12) := box12112_16_gram165_leftRows.map Grid.ofRows
private theorem box12112_16_gram165_left_eq : splitChild? row12112Orientation.signs box12112_16_gram165_run0 0 0 2 8 (-183840956603774) false = box12112_16_gram165_left := by decide +kernel

private def box12112_16_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram165_run0 0 0 2 8 (-183840956603774) true).map Grid.toRows)
private def box12112_16_gram165_right : Option (Grid 12) := box12112_16_gram165_rightRows.map Grid.ofRows
private theorem box12112_16_gram165_right_eq : splitChild? row12112Orientation.signs box12112_16_gram165_run0 0 0 2 8 (-183840956603774) true = box12112_16_gram165_right := by decide +kernel

private def box12112_16_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram165_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_16_gram166_run0 : Option (Grid 12) := box12112_16_gram166_run0Rows.map Grid.ofRows
private theorem box12112_16_gram166_run0_eq : (box12112_16_gram165_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_16_gram166_run0 := by decide +kernel

private theorem box12112_16_gram166_run : box12112_16_gram165_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_16_gram166_run0 :=
  box12112_16_gram166_run0_eq

def box12112_16_gram166 : Tree 12 := .close 1 0x8120
private theorem box12112_16_gram166_checked : box12112_16_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram166_run (by decide +kernel)

private theorem box12112_16_gram167_run : box12112_16_gram165_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram165_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram165_right

private def box12112_16_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram165_right 0 0 2 3 (34954028040802) false).map Grid.toRows)
private def box12112_16_gram167_left : Option (Grid 12) := box12112_16_gram167_leftRows.map Grid.ofRows
private theorem box12112_16_gram167_left_eq : splitChild? row12112Orientation.signs box12112_16_gram165_right 0 0 2 3 (34954028040802) false = box12112_16_gram167_left := by decide +kernel

private def box12112_16_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram165_right 0 0 2 3 (34954028040802) true).map Grid.toRows)
private def box12112_16_gram167_right : Option (Grid 12) := box12112_16_gram167_rightRows.map Grid.ofRows
private theorem box12112_16_gram167_right_eq : splitChild? row12112Orientation.signs box12112_16_gram165_right 0 0 2 3 (34954028040802) true = box12112_16_gram167_right := by decide +kernel

private def box12112_16_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram167_left.bind (run row12112Orientation.signs 4 0x4210728351322130))).map Grid.toRows)
private def box12112_16_gram168_run0 : Option (Grid 12) := box12112_16_gram168_run0Rows.map Grid.ofRows
private theorem box12112_16_gram168_run0_eq : (box12112_16_gram167_left.bind (run row12112Orientation.signs 4 0x4210728351322130)) = box12112_16_gram168_run0 := by decide +kernel

private theorem box12112_16_gram168_run : box12112_16_gram167_left.bind (run row12112Orientation.signs 4 0x4210728351322130) = box12112_16_gram168_run0 :=
  box12112_16_gram168_run0_eq

private def box12112_16_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram168_run0 0 0 3 6 (3991214769448) false).map Grid.toRows)
private def box12112_16_gram168_left : Option (Grid 12) := box12112_16_gram168_leftRows.map Grid.ofRows
private theorem box12112_16_gram168_left_eq : splitChild? row12112Orientation.signs box12112_16_gram168_run0 0 0 3 6 (3991214769448) false = box12112_16_gram168_left := by decide +kernel

private def box12112_16_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram168_run0 0 0 3 6 (3991214769448) true).map Grid.toRows)
private def box12112_16_gram168_right : Option (Grid 12) := box12112_16_gram168_rightRows.map Grid.ofRows
private theorem box12112_16_gram168_right_eq : splitChild? row12112Orientation.signs box12112_16_gram168_run0 0 0 3 6 (3991214769448) true = box12112_16_gram168_right := by decide +kernel

private def box12112_16_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram168_left.bind (run row12112Orientation.signs 13 0x917276327132b3877285b8637563506286327632653261326032))).map Grid.toRows)
private def box12112_16_gram169_run0 : Option (Grid 12) := box12112_16_gram169_run0Rows.map Grid.ofRows
private theorem box12112_16_gram169_run0_eq : (box12112_16_gram168_left.bind (run row12112Orientation.signs 13 0x917276327132b3877285b8637563506286327632653261326032)) = box12112_16_gram169_run0 := by decide +kernel

private theorem box12112_16_gram169_run : box12112_16_gram168_left.bind (run row12112Orientation.signs 13 0x917276327132b3877285b8637563506286327632653261326032) = box12112_16_gram169_run0 :=
  box12112_16_gram169_run0_eq

private def box12112_16_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram169_run0 0 0 2 8 (-172297390731940) false).map Grid.toRows)
private def box12112_16_gram169_left : Option (Grid 12) := box12112_16_gram169_leftRows.map Grid.ofRows
private theorem box12112_16_gram169_left_eq : splitChild? row12112Orientation.signs box12112_16_gram169_run0 0 0 2 8 (-172297390731940) false = box12112_16_gram169_left := by decide +kernel

private def box12112_16_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram169_run0 0 0 2 8 (-172297390731940) true).map Grid.toRows)
private def box12112_16_gram169_right : Option (Grid 12) := box12112_16_gram169_rightRows.map Grid.ofRows
private theorem box12112_16_gram169_right_eq : splitChild? row12112Orientation.signs box12112_16_gram169_run0 0 0 2 8 (-172297390731940) true = box12112_16_gram169_right := by decide +kernel

private def box12112_16_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram169_left.bind (run row12112Orientation.signs 32 0xa6b3a653b372a321a380a150215051baa0b8b0a8a3b7a0b7b1a5a285a875b863b563b263b1635163b063b372a1728062b1327132a051a72175806197a2857285a875a194b173b26351638653a7b2917280626052763275326532713270326197b387928691767285768375837283b8638653538250828632))).map Grid.toRows)
private def box12112_16_gram170_run0 : Option (Grid 12) := box12112_16_gram170_run0Rows.map Grid.ofRows
private theorem box12112_16_gram170_run0_eq : (box12112_16_gram169_left.bind (run row12112Orientation.signs 32 0xa6b3a653b372a321a380a150215051baa0b8b0a8a3b7a0b7b1a5a285a875b863b563b263b1635163b063b372a1728062b1327132a051a72175806197a2857285a875a194b173b26351638653a7b2917280626052763275326532713270326197b387928691767285768375837283b8638653538250828632)) = box12112_16_gram170_run0 := by decide +kernel

private def box12112_16_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram170_run0.bind (run row12112Orientation.signs 28 0xa6b3a653b372a321a380a150215051baa0b8b0a8a3b7a0b7b1a5a285a875b863b563b263b1635163b063b372a1728062b1327132a051a721))).map Grid.toRows)
private def box12112_16_gram170_run32 : Option (Grid 12) := box12112_16_gram170_run32Rows.map Grid.ofRows
private theorem box12112_16_gram170_run32_eq : (box12112_16_gram170_run0.bind (run row12112Orientation.signs 28 0xa6b3a653b372a321a380a150215051baa0b8b0a8a3b7a0b7b1a5a285a875b863b563b263b1635163b063b372a1728062b1327132a051a721)) = box12112_16_gram170_run32 := by decide +kernel

private theorem box12112_16_gram170_run : box12112_16_gram169_left.bind (run row12112Orientation.signs 60 0xa6b3a653b372a321a380a150215051baa0b8b0a8a3b7a0b7b1a5a285a875b863b563b263b1635163b063b372a1728062b1327132a051a72175806197a2857285a875a194b173b26351638653a7b2917280626052763275326532713270326197b387928691767285768375837283b8638653538250828632) = box12112_16_gram170_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xa6b3a653b372a321a380a150215051baa0b8b0a8a3b7a0b7b1a5a285a875b863b563b263b1635163b063b372a1728062b1327132a051a72175806197a2857285a875a194b173b26351638653a7b2917280626052763275326532713270326197b387928691767285768375837283b8638653538250828632 box12112_16_gram170_run0_eq (box12112_16_gram170_run32_eq)

def box12112_16_gram170 : Tree 12 := .close 60 0xa6b3a653b372a321a380a150215051baa0b8b0a8a3b7a0b7b1a5a285a875b863b563b263b1635163b063b372a1728062b1327132a051a72175806197a2857285a875a194b173b26351638653a7b2917280626052763275326532713270326197b387928691767285768375837283b8638653538250828632
private theorem box12112_16_gram170_checked : box12112_16_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram169_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram170_run (by decide +kernel)

private def box12112_16_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram169_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b163b372b263b3727285b263))).map Grid.toRows)
private def box12112_16_gram171_run0 : Option (Grid 12) := box12112_16_gram171_run0Rows.map Grid.ofRows
private theorem box12112_16_gram171_run0_eq : (box12112_16_gram169_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b163b372b263b3727285b263)) = box12112_16_gram171_run0 := by decide +kernel

private theorem box12112_16_gram171_run : box12112_16_gram169_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b163b372b263b3727285b263) = box12112_16_gram171_run0 :=
  box12112_16_gram171_run0_eq

private def box12112_16_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram171_run0 0 0 2 3 (28592531219447) false).map Grid.toRows)
private def box12112_16_gram171_left : Option (Grid 12) := box12112_16_gram171_leftRows.map Grid.ofRows
private theorem box12112_16_gram171_left_eq : splitChild? row12112Orientation.signs box12112_16_gram171_run0 0 0 2 3 (28592531219447) false = box12112_16_gram171_left := by decide +kernel

private def box12112_16_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram171_run0 0 0 2 3 (28592531219447) true).map Grid.toRows)
private def box12112_16_gram171_right : Option (Grid 12) := box12112_16_gram171_rightRows.map Grid.ofRows
private theorem box12112_16_gram171_right_eq : splitChild? row12112Orientation.signs box12112_16_gram171_run0 0 0 2 3 (28592531219447) true = box12112_16_gram171_right := by decide +kernel

private def box12112_16_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram171_left.bind (run row12112Orientation.signs 18 0x3041436554bab563b372b4324251421054ba7285b563b2635163b3727532653261322130))).map Grid.toRows)
private def box12112_16_gram172_run0 : Option (Grid 12) := box12112_16_gram172_run0Rows.map Grid.ofRows
private theorem box12112_16_gram172_run0_eq : (box12112_16_gram171_left.bind (run row12112Orientation.signs 18 0x3041436554bab563b372b4324251421054ba7285b563b2635163b3727532653261322130)) = box12112_16_gram172_run0 := by decide +kernel

private theorem box12112_16_gram172_run : box12112_16_gram171_left.bind (run row12112Orientation.signs 18 0x3041436554bab563b372b4324251421054ba7285b563b2635163b3727532653261322130) = box12112_16_gram172_run0 :=
  box12112_16_gram172_run0_eq

def box12112_16_gram172 : Tree 12 := .close 18 0x3041436554bab563b372b4324251421054ba7285b563b2635163b3727532653261322130
private theorem box12112_16_gram172_checked : box12112_16_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram171_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram172_run (by decide +kernel)

private def box12112_16_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram171_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_16_gram173_run0 : Option (Grid 12) := box12112_16_gram173_run0Rows.map Grid.ofRows
private theorem box12112_16_gram173_run0_eq : (box12112_16_gram171_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_16_gram173_run0 := by decide +kernel

private theorem box12112_16_gram173_run : box12112_16_gram171_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_16_gram173_run0 :=
  box12112_16_gram173_run0_eq

def box12112_16_gram173 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_16_gram173_checked : box12112_16_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram171_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram173_run (by decide +kernel)

def box12112_16_gram171 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b163b372b263b3727285b263 2 3 (28592531219447) box12112_16_gram172 box12112_16_gram173
private theorem box12112_16_gram171_checked : box12112_16_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram171_run box12112_16_gram171_left_eq box12112_16_gram171_right_eq box12112_16_gram172_checked box12112_16_gram173_checked

def box12112_16_gram169 : Tree 12 := .split 13 0x917276327132b3877285b8637563506286327632653261326032 2 8 (-172297390731940) box12112_16_gram170 box12112_16_gram171
private theorem box12112_16_gram169_checked : box12112_16_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram168_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram169_run box12112_16_gram169_left_eq box12112_16_gram169_right_eq box12112_16_gram170_checked box12112_16_gram171_checked

private def box12112_16_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram168_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b165b263b372a05272857563b26351635062763265326132))).map Grid.toRows)
private def box12112_16_gram174_run0 : Option (Grid 12) := box12112_16_gram174_run0Rows.map Grid.ofRows
private theorem box12112_16_gram174_run0_eq : (box12112_16_gram168_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b165b263b372a05272857563b26351635062763265326132)) = box12112_16_gram174_run0 := by decide +kernel

private theorem box12112_16_gram174_run : box12112_16_gram168_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b165b263b372a05272857563b26351635062763265326132) = box12112_16_gram174_run0 :=
  box12112_16_gram174_run0_eq

private def box12112_16_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram174_run0 0 0 2 8 (-172297390731940) false).map Grid.toRows)
private def box12112_16_gram174_left : Option (Grid 12) := box12112_16_gram174_leftRows.map Grid.ofRows
private theorem box12112_16_gram174_left_eq : splitChild? row12112Orientation.signs box12112_16_gram174_run0 0 0 2 8 (-172297390731940) false = box12112_16_gram174_left := by decide +kernel

private def box12112_16_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram174_run0 0 0 2 8 (-172297390731940) true).map Grid.toRows)
private def box12112_16_gram174_right : Option (Grid 12) := box12112_16_gram174_rightRows.map Grid.ofRows
private theorem box12112_16_gram174_right_eq : splitChild? row12112Orientation.signs box12112_16_gram174_run0 0 0 2 8 (-172297390731940) true = box12112_16_gram174_right := by decide +kernel

private def box12112_16_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram174_left.bind (run row12112Orientation.signs 28 0x51bab1a5a194b5635163b37291726532b1327132a1505130a0b89286a8b57285b56375635163b06386535382b0825082b372b83286328032))).map Grid.toRows)
private def box12112_16_gram175_run0 : Option (Grid 12) := box12112_16_gram175_run0Rows.map Grid.ofRows
private theorem box12112_16_gram175_run0_eq : (box12112_16_gram174_left.bind (run row12112Orientation.signs 28 0x51bab1a5a194b5635163b37291726532b1327132a1505130a0b89286a8b57285b56375635163b06386535382b0825082b372b83286328032)) = box12112_16_gram175_run0 := by decide +kernel

private theorem box12112_16_gram175_run : box12112_16_gram174_left.bind (run row12112Orientation.signs 28 0x51bab1a5a194b5635163b37291726532b1327132a1505130a0b89286a8b57285b56375635163b06386535382b0825082b372b83286328032) = box12112_16_gram175_run0 :=
  box12112_16_gram175_run0_eq

def box12112_16_gram175 : Tree 12 := .close 28 0x51bab1a5a194b5635163b37291726532b1327132a1505130a0b89286a8b57285b56375635163b06386535382b0825082b372b83286328032
private theorem box12112_16_gram175_checked : box12112_16_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram174_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram175_run (by decide +kernel)

private def box12112_16_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram174_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4636453b432b132431054bab372b43242314031431043b24251405154bab563b263b372b4324251431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372))).map Grid.toRows)
private def box12112_16_gram176_run0 : Option (Grid 12) := box12112_16_gram176_run0Rows.map Grid.ofRows
private theorem box12112_16_gram176_run0_eq : (box12112_16_gram174_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4636453b432b132431054bab372b43242314031431043b24251405154bab563b263b372b4324251431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372)) = box12112_16_gram176_run0 := by decide +kernel

private def box12112_16_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram176_run0.bind (run row12112Orientation.signs 6 0xb1a4a154b4636453b432b132))).map Grid.toRows)
private def box12112_16_gram176_run32 : Option (Grid 12) := box12112_16_gram176_run32Rows.map Grid.ofRows
private theorem box12112_16_gram176_run32_eq : (box12112_16_gram176_run0.bind (run row12112Orientation.signs 6 0xb1a4a154b4636453b432b132)) = box12112_16_gram176_run32 := by decide +kernel

private theorem box12112_16_gram176_run : box12112_16_gram174_right.bind (run row12112Orientation.signs 38 0xb1a4a154b4636453b432b132431054bab372b43242314031431043b24251405154bab563b263b372b4324251431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372) = box12112_16_gram176_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4a154b4636453b432b132431054bab372b43242314031431043b24251405154bab563b263b372b4324251431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372 box12112_16_gram176_run0_eq (box12112_16_gram176_run32_eq)

def box12112_16_gram176 : Tree 12 := .close 38 0xb1a4a154b4636453b432b132431054bab372b43242314031431043b24251405154bab563b263b372b4324251431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372
private theorem box12112_16_gram176_checked : box12112_16_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram174_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram176_run (by decide +kernel)

def box12112_16_gram174 : Tree 12 := .split 18 0xb263b372b263b372b263b372b165b263b372a05272857563b26351635062763265326132 2 8 (-172297390731940) box12112_16_gram175 box12112_16_gram176
private theorem box12112_16_gram174_checked : box12112_16_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram168_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram174_run box12112_16_gram174_left_eq box12112_16_gram174_right_eq box12112_16_gram175_checked box12112_16_gram176_checked

def box12112_16_gram168 : Tree 12 := .split 4 0x4210728351322130 3 6 (3991214769448) box12112_16_gram169 box12112_16_gram174
private theorem box12112_16_gram168_checked : box12112_16_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram167_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram168_run box12112_16_gram168_left_eq box12112_16_gram168_right_eq box12112_16_gram169_checked box12112_16_gram174_checked

private def box12112_16_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram167_right.bind (run row12112Orientation.signs 14 0x81968691619881969183865393628152863281326132513292712130))).map Grid.toRows)
private def box12112_16_gram177_run0 : Option (Grid 12) := box12112_16_gram177_run0Rows.map Grid.ofRows
private theorem box12112_16_gram177_run0_eq : (box12112_16_gram167_right.bind (run row12112Orientation.signs 14 0x81968691619881969183865393628152863281326132513292712130)) = box12112_16_gram177_run0 := by decide +kernel

private theorem box12112_16_gram177_run : box12112_16_gram167_right.bind (run row12112Orientation.signs 14 0x81968691619881969183865393628152863281326132513292712130) = box12112_16_gram177_run0 :=
  box12112_16_gram177_run0_eq

def box12112_16_gram177 : Tree 12 := .close 14 0x81968691619881969183865393628152863281326132513292712130
private theorem box12112_16_gram177_checked : box12112_16_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram167_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram177_run (by decide +kernel)

def box12112_16_gram167 : Tree 12 := .split 0 0x0 2 3 (34954028040802) box12112_16_gram168 box12112_16_gram177
private theorem box12112_16_gram167_checked : box12112_16_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram165_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram167_run box12112_16_gram167_left_eq box12112_16_gram167_right_eq box12112_16_gram168_checked box12112_16_gram177_checked

def box12112_16_gram165 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-183840956603774) box12112_16_gram166 box12112_16_gram167
private theorem box12112_16_gram165_checked : box12112_16_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram147_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram165_run box12112_16_gram165_left_eq box12112_16_gram165_right_eq box12112_16_gram166_checked box12112_16_gram167_checked

def box12112_16_gram147 : Tree 12 := .split 2 0x72832130 3 6 (-7946248382199) box12112_16_gram148 box12112_16_gram165
private theorem box12112_16_gram147_checked : box12112_16_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram146_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram147_run box12112_16_gram147_left_eq box12112_16_gram147_right_eq box12112_16_gram148_checked box12112_16_gram165_checked

private def box12112_16_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram146_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram178_run0 : Option (Grid 12) := box12112_16_gram178_run0Rows.map Grid.ofRows
private theorem box12112_16_gram178_run0_eq : (box12112_16_gram146_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram178_run0 := by decide +kernel

private theorem box12112_16_gram178_run : box12112_16_gram146_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram178_run0 :=
  box12112_16_gram178_run0_eq

def box12112_16_gram178 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram178_checked : box12112_16_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram146_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram178_run (by decide +kernel)

def box12112_16_gram146 : Tree 12 := .split 0 0x0 2 3 (47677021683513) box12112_16_gram147 box12112_16_gram178
theorem box12112_16_gram146_checked : box12112_16_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram145_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram146_run box12112_16_gram146_left_eq box12112_16_gram146_right_eq box12112_16_gram147_checked box12112_16_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
