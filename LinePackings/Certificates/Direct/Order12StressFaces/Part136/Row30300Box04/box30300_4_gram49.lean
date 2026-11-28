module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds

/-! # Gram checks for row 30300 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram1_right.bind (run row30300Orientation.signs 3 0x85b660525061))).map Grid.toRows)
private def box30300_4_gram49_run0 : Option (Grid 12) := box30300_4_gram49_run0Rows.map Grid.ofRows
private theorem box30300_4_gram49_run0_eq : (box30300_4_gram1_right.bind (run row30300Orientation.signs 3 0x85b660525061)) = box30300_4_gram49_run0 := by decide +kernel

private theorem box30300_4_gram49_run : box30300_4_gram1_right.bind (run row30300Orientation.signs 3 0x85b660525061) = box30300_4_gram49_run0 :=
  box30300_4_gram49_run0_eq

private def box30300_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram49_run0 0 0 4 5 (64837470614226) false).map Grid.toRows)
private def box30300_4_gram49_left : Option (Grid 12) := box30300_4_gram49_leftRows.map Grid.ofRows
private theorem box30300_4_gram49_left_eq : splitChild? row30300Orientation.signs box30300_4_gram49_run0 0 0 4 5 (64837470614226) false = box30300_4_gram49_left := by decide +kernel

private def box30300_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram49_run0 0 0 4 5 (64837470614226) true).map Grid.toRows)
private def box30300_4_gram49_right : Option (Grid 12) := box30300_4_gram49_rightRows.map Grid.ofRows
private theorem box30300_4_gram49_right_eq : splitChild? row30300Orientation.signs box30300_4_gram49_run0 0 0 4 5 (64837470614226) true = box30300_4_gram49_right := by decide +kernel

private def box30300_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram49_left.bind (run row30300Orientation.signs 26 0x9154605254915061b496a1956194a95496549154549196b891546591549198649654915454913120915421545491a94121949154))).map Grid.toRows)
private def box30300_4_gram50_run0 : Option (Grid 12) := box30300_4_gram50_run0Rows.map Grid.ofRows
private theorem box30300_4_gram50_run0_eq : (box30300_4_gram49_left.bind (run row30300Orientation.signs 26 0x9154605254915061b496a1956194a95496549154549196b891546591549198649654915454913120915421545491a94121949154)) = box30300_4_gram50_run0 := by decide +kernel

private theorem box30300_4_gram50_run : box30300_4_gram49_left.bind (run row30300Orientation.signs 26 0x9154605254915061b496a1956194a95496549154549196b891546591549198649654915454913120915421545491a94121949154) = box30300_4_gram50_run0 :=
  box30300_4_gram50_run0_eq

private def box30300_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram50_run0 0 0 5 6 (134524804310231) false).map Grid.toRows)
private def box30300_4_gram50_left : Option (Grid 12) := box30300_4_gram50_leftRows.map Grid.ofRows
private theorem box30300_4_gram50_left_eq : splitChild? row30300Orientation.signs box30300_4_gram50_run0 0 0 5 6 (134524804310231) false = box30300_4_gram50_left := by decide +kernel

private def box30300_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram50_run0 0 0 5 6 (134524804310231) true).map Grid.toRows)
private def box30300_4_gram50_right : Option (Grid 12) := box30300_4_gram50_rightRows.map Grid.ofRows
private theorem box30300_4_gram50_right_eq : splitChild? row30300Orientation.signs box30300_4_gram50_run0 0 0 5 6 (134524804310231) true = box30300_4_gram50_right := by decide +kernel

private def box30300_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram50_left.bind (run row30300Orientation.signs 26 0x5491b561b361a3619361316093b8a2549154615460525491b36150613160b194618491548154b4968196a1958564a95496545491))).map Grid.toRows)
private def box30300_4_gram51_run0 : Option (Grid 12) := box30300_4_gram51_run0Rows.map Grid.ofRows
private theorem box30300_4_gram51_run0_eq : (box30300_4_gram50_left.bind (run row30300Orientation.signs 26 0x5491b561b361a3619361316093b8a2549154615460525491b36150613160b194618491548154b4968196a1958564a95496545491)) = box30300_4_gram51_run0 := by decide +kernel

private theorem box30300_4_gram51_run : box30300_4_gram50_left.bind (run row30300Orientation.signs 26 0x5491b561b361a3619361316093b8a2549154615460525491b36150613160b194618491548154b4968196a1958564a95496545491) = box30300_4_gram51_run0 :=
  box30300_4_gram51_run0_eq

private def box30300_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram51_run0 0 0 5 6 (119979068107242) false).map Grid.toRows)
private def box30300_4_gram51_left : Option (Grid 12) := box30300_4_gram51_leftRows.map Grid.ofRows
private theorem box30300_4_gram51_left_eq : splitChild? row30300Orientation.signs box30300_4_gram51_run0 0 0 5 6 (119979068107242) false = box30300_4_gram51_left := by decide +kernel

private def box30300_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram51_run0 0 0 5 6 (119979068107242) true).map Grid.toRows)
private def box30300_4_gram51_right : Option (Grid 12) := box30300_4_gram51_rightRows.map Grid.ofRows
private theorem box30300_4_gram51_right_eq : splitChild? row30300Orientation.signs box30300_4_gram51_run0 0 0 5 6 (119979068107242) true = box30300_4_gram51_right := by decide +kernel

private def box30300_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram51_left.bind (run row30300Orientation.signs 11 0x321032a8a3b731a6ba85a685a2858265216585646154))).map Grid.toRows)
private def box30300_4_gram52_run0 : Option (Grid 12) := box30300_4_gram52_run0Rows.map Grid.ofRows
private theorem box30300_4_gram52_run0_eq : (box30300_4_gram51_left.bind (run row30300Orientation.signs 11 0x321032a8a3b731a6ba85a685a2858265216585646154)) = box30300_4_gram52_run0 := by decide +kernel

private theorem box30300_4_gram52_run : box30300_4_gram51_left.bind (run row30300Orientation.signs 11 0x321032a8a3b731a6ba85a685a2858265216585646154) = box30300_4_gram52_run0 :=
  box30300_4_gram52_run0_eq

def box30300_4_gram52 : Tree 12 := .close 11 0x321032a8a3b731a6ba85a685a2858265216585646154
private theorem box30300_4_gram52_checked : box30300_4_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram51_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram52_run (by decide +kernel)

private def box30300_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram51_right.bind (run row30300Orientation.signs 27 0xb3a7a39797a5ba5475b3ba73b3a1ba61a361936153615341a631312053a832a8b3a7b49643968296a68521658564ba5496546154b561))).map Grid.toRows)
private def box30300_4_gram53_run0 : Option (Grid 12) := box30300_4_gram53_run0Rows.map Grid.ofRows
private theorem box30300_4_gram53_run0_eq : (box30300_4_gram51_right.bind (run row30300Orientation.signs 27 0xb3a7a39797a5ba5475b3ba73b3a1ba61a361936153615341a631312053a832a8b3a7b49643968296a68521658564ba5496546154b561)) = box30300_4_gram53_run0 := by decide +kernel

private theorem box30300_4_gram53_run : box30300_4_gram51_right.bind (run row30300Orientation.signs 27 0xb3a7a39797a5ba5475b3ba73b3a1ba61a361936153615341a631312053a832a8b3a7b49643968296a68521658564ba5496546154b561) = box30300_4_gram53_run0 :=
  box30300_4_gram53_run0_eq

def box30300_4_gram53 : Tree 12 := .close 27 0xb3a7a39797a5ba5475b3ba73b3a1ba61a361936153615341a631312053a832a8b3a7b49643968296a68521658564ba5496546154b561
private theorem box30300_4_gram53_checked : box30300_4_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram53_run (by decide +kernel)

def box30300_4_gram51 : Tree 12 := .split 26 0x5491b561b361a3619361316093b8a2549154615460525491b36150613160b194618491548154b4968196a1958564a95496545491 5 6 (119979068107242) box30300_4_gram52 box30300_4_gram53
private theorem box30300_4_gram51_checked : box30300_4_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram50_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram51_run box30300_4_gram51_left_eq box30300_4_gram51_right_eq box30300_4_gram52_checked box30300_4_gram53_checked

private def box30300_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram50_right.bind (run row30300Orientation.signs 25 0x438143515360316065b853a885b681b6b896819661b5b165b194b5648564965453625062605265915491a361506132603160))).map Grid.toRows)
private def box30300_4_gram54_run0 : Option (Grid 12) := box30300_4_gram54_run0Rows.map Grid.ofRows
private theorem box30300_4_gram54_run0_eq : (box30300_4_gram50_right.bind (run row30300Orientation.signs 25 0x438143515360316065b853a885b681b6b896819661b5b165b194b5648564965453625062605265915491a361506132603160)) = box30300_4_gram54_run0 := by decide +kernel

private theorem box30300_4_gram54_run : box30300_4_gram50_right.bind (run row30300Orientation.signs 25 0x438143515360316065b853a885b681b6b896819661b5b165b194b5648564965453625062605265915491a361506132603160) = box30300_4_gram54_run0 :=
  box30300_4_gram54_run0_eq

def box30300_4_gram54 : Tree 12 := .close 25 0x438143515360316065b853a885b681b6b896819661b5b165b194b5648564965453625062605265915491a361506132603160
private theorem box30300_4_gram54_checked : box30300_4_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram54_run (by decide +kernel)

def box30300_4_gram50 : Tree 12 := .split 26 0x9154605254915061b496a1956194a95496549154549196b891546591549198649654915454913120915421545491a94121949154 5 6 (134524804310231) box30300_4_gram51 box30300_4_gram54
private theorem box30300_4_gram50_checked : box30300_4_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram49_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram50_run box30300_4_gram50_left_eq box30300_4_gram50_right_eq box30300_4_gram51_checked box30300_4_gram54_checked

private theorem box30300_4_gram55_run : box30300_4_gram49_right.bind (run row30300Orientation.signs 0 0x0) = box30300_4_gram49_right :=
  run_from_zero row30300Orientation.signs 0 box30300_4_gram49_right

private def box30300_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram49_right 0 0 5 6 (138094736620032) false).map Grid.toRows)
private def box30300_4_gram55_left : Option (Grid 12) := box30300_4_gram55_leftRows.map Grid.ofRows
private theorem box30300_4_gram55_left_eq : splitChild? row30300Orientation.signs box30300_4_gram49_right 0 0 5 6 (138094736620032) false = box30300_4_gram55_left := by decide +kernel

private def box30300_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram49_right 0 0 5 6 (138094736620032) true).map Grid.toRows)
private def box30300_4_gram55_right : Option (Grid 12) := box30300_4_gram55_rightRows.map Grid.ofRows
private theorem box30300_4_gram55_right_eq : splitChild? row30300Orientation.signs box30300_4_gram49_right 0 0 5 6 (138094736620032) true = box30300_4_gram55_right := by decide +kernel

private theorem box30300_4_gram56_run : box30300_4_gram55_left.bind (run row30300Orientation.signs 0 0x0) = box30300_4_gram55_left :=
  run_from_zero row30300Orientation.signs 0 box30300_4_gram55_left

private def box30300_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram55_left 0 0 4 5 (88303735957384) false).map Grid.toRows)
private def box30300_4_gram56_left : Option (Grid 12) := box30300_4_gram56_leftRows.map Grid.ofRows
private theorem box30300_4_gram56_left_eq : splitChild? row30300Orientation.signs box30300_4_gram55_left 0 0 4 5 (88303735957384) false = box30300_4_gram56_left := by decide +kernel

private def box30300_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram55_left 0 0 4 5 (88303735957384) true).map Grid.toRows)
private def box30300_4_gram56_right : Option (Grid 12) := box30300_4_gram56_rightRows.map Grid.ofRows
private theorem box30300_4_gram56_right_eq : splitChild? row30300Orientation.signs box30300_4_gram55_left 0 0 4 5 (88303735957384) true = box30300_4_gram56_right := by decide +kernel

private def box30300_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram56_left.bind (run row30300Orientation.signs 5 0x31202154a94121949154))).map Grid.toRows)
private def box30300_4_gram57_run0 : Option (Grid 12) := box30300_4_gram57_run0Rows.map Grid.ofRows
private theorem box30300_4_gram57_run0_eq : (box30300_4_gram56_left.bind (run row30300Orientation.signs 5 0x31202154a94121949154)) = box30300_4_gram57_run0 := by decide +kernel

private theorem box30300_4_gram57_run : box30300_4_gram56_left.bind (run row30300Orientation.signs 5 0x31202154a94121949154) = box30300_4_gram57_run0 :=
  box30300_4_gram57_run0_eq

private def box30300_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram57_run0 0 0 5 6 (121764034262143) false).map Grid.toRows)
private def box30300_4_gram57_left : Option (Grid 12) := box30300_4_gram57_leftRows.map Grid.ofRows
private theorem box30300_4_gram57_left_eq : splitChild? row30300Orientation.signs box30300_4_gram57_run0 0 0 5 6 (121764034262143) false = box30300_4_gram57_left := by decide +kernel

private def box30300_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram57_run0 0 0 5 6 (121764034262143) true).map Grid.toRows)
private def box30300_4_gram57_right : Option (Grid 12) := box30300_4_gram57_rightRows.map Grid.ofRows
private theorem box30300_4_gram57_right_eq : splitChild? row30300Orientation.signs box30300_4_gram57_run0 0 0 5 6 (121764034262143) true = box30300_4_gram57_right := by decide +kernel

private theorem box30300_4_gram58_run : box30300_4_gram57_left.bind (run row30300Orientation.signs 0 0x0) = box30300_4_gram57_left :=
  run_from_zero row30300Orientation.signs 0 box30300_4_gram57_left

private def box30300_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram57_left 0 0 4 5 (76570603285805) false).map Grid.toRows)
private def box30300_4_gram58_left : Option (Grid 12) := box30300_4_gram58_leftRows.map Grid.ofRows
private theorem box30300_4_gram58_left_eq : splitChild? row30300Orientation.signs box30300_4_gram57_left 0 0 4 5 (76570603285805) false = box30300_4_gram58_left := by decide +kernel

private def box30300_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram57_left 0 0 4 5 (76570603285805) true).map Grid.toRows)
private def box30300_4_gram58_right : Option (Grid 12) := box30300_4_gram58_rightRows.map Grid.ofRows
private theorem box30300_4_gram58_right_eq : splitChild? row30300Orientation.signs box30300_4_gram57_left 0 0 4 5 (76570603285805) true = box30300_4_gram58_right := by decide +kernel

private def box30300_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram58_left.bind (run row30300Orientation.signs 9 0xa3613160a6526052a195a954a941a2549154))).map Grid.toRows)
private def box30300_4_gram59_run0 : Option (Grid 12) := box30300_4_gram59_run0Rows.map Grid.ofRows
private theorem box30300_4_gram59_run0_eq : (box30300_4_gram58_left.bind (run row30300Orientation.signs 9 0xa3613160a6526052a195a954a941a2549154)) = box30300_4_gram59_run0 := by decide +kernel

private theorem box30300_4_gram59_run : box30300_4_gram58_left.bind (run row30300Orientation.signs 9 0xa3613160a6526052a195a954a941a2549154) = box30300_4_gram59_run0 :=
  box30300_4_gram59_run0_eq

private def box30300_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram59_run0 0 0 5 6 (113598683083198) false).map Grid.toRows)
private def box30300_4_gram59_left : Option (Grid 12) := box30300_4_gram59_leftRows.map Grid.ofRows
private theorem box30300_4_gram59_left_eq : splitChild? row30300Orientation.signs box30300_4_gram59_run0 0 0 5 6 (113598683083198) false = box30300_4_gram59_left := by decide +kernel

private def box30300_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram59_run0 0 0 5 6 (113598683083198) true).map Grid.toRows)
private def box30300_4_gram59_right : Option (Grid 12) := box30300_4_gram59_rightRows.map Grid.ofRows
private theorem box30300_4_gram59_right_eq : splitChild? row30300Orientation.signs box30300_4_gram59_run0 0 0 5 6 (113598683083198) true = box30300_4_gram59_right := by decide +kernel

private def box30300_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram59_left.bind (run row30300Orientation.signs 13 0xa65353626352a36131605310321053a831a6a685216585646154))).map Grid.toRows)
private def box30300_4_gram60_run0 : Option (Grid 12) := box30300_4_gram60_run0Rows.map Grid.ofRows
private theorem box30300_4_gram60_run0_eq : (box30300_4_gram59_left.bind (run row30300Orientation.signs 13 0xa65353626352a36131605310321053a831a6a685216585646154)) = box30300_4_gram60_run0 := by decide +kernel

private theorem box30300_4_gram60_run : box30300_4_gram59_left.bind (run row30300Orientation.signs 13 0xa65353626352a36131605310321053a831a6a685216585646154) = box30300_4_gram60_run0 :=
  box30300_4_gram60_run0_eq

def box30300_4_gram60 : Tree 12 := .close 13 0xa65353626352a36131605310321053a831a6a685216585646154
private theorem box30300_4_gram60_checked : box30300_4_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram59_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram60_run (by decide +kernel)

private def box30300_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram59_right.bind (run row30300Orientation.signs 27 0xa43243513120321043953265316593615361312053a832a853982165a2546154a3619361316093b88265426561949864856496546052))).map Grid.toRows)
private def box30300_4_gram61_run0 : Option (Grid 12) := box30300_4_gram61_run0Rows.map Grid.ofRows
private theorem box30300_4_gram61_run0_eq : (box30300_4_gram59_right.bind (run row30300Orientation.signs 27 0xa43243513120321043953265316593615361312053a832a853982165a2546154a3619361316093b88265426561949864856496546052)) = box30300_4_gram61_run0 := by decide +kernel

private theorem box30300_4_gram61_run : box30300_4_gram59_right.bind (run row30300Orientation.signs 27 0xa43243513120321043953265316593615361312053a832a853982165a2546154a3619361316093b88265426561949864856496546052) = box30300_4_gram61_run0 :=
  box30300_4_gram61_run0_eq

def box30300_4_gram61 : Tree 12 := .close 27 0xa43243513120321043953265316593615361312053a832a853982165a2546154a3619361316093b88265426561949864856496546052
private theorem box30300_4_gram61_checked : box30300_4_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram61_run (by decide +kernel)

def box30300_4_gram59 : Tree 12 := .split 9 0xa3613160a6526052a195a954a941a2549154 5 6 (113598683083198) box30300_4_gram60 box30300_4_gram61
private theorem box30300_4_gram59_checked : box30300_4_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram59_run box30300_4_gram59_left_eq box30300_4_gram59_right_eq box30300_4_gram60_checked box30300_4_gram61_checked

private def box30300_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram58_right.bind (run row30300Orientation.signs 8 0xb3618196b194a195b465a95496549154))).map Grid.toRows)
private def box30300_4_gram62_run0 : Option (Grid 12) := box30300_4_gram62_run0Rows.map Grid.ofRows
private theorem box30300_4_gram62_run0_eq : (box30300_4_gram58_right.bind (run row30300Orientation.signs 8 0xb3618196b194a195b465a95496549154)) = box30300_4_gram62_run0 := by decide +kernel

private theorem box30300_4_gram62_run : box30300_4_gram58_right.bind (run row30300Orientation.signs 8 0xb3618196b194a195b465a95496549154) = box30300_4_gram62_run0 :=
  box30300_4_gram62_run0_eq

private def box30300_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram62_run0 0 0 5 6 (113598683083198) false).map Grid.toRows)
private def box30300_4_gram62_left : Option (Grid 12) := box30300_4_gram62_leftRows.map Grid.ofRows
private theorem box30300_4_gram62_left_eq : splitChild? row30300Orientation.signs box30300_4_gram62_run0 0 0 5 6 (113598683083198) false = box30300_4_gram62_left := by decide +kernel

private def box30300_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram62_run0 0 0 5 6 (113598683083198) true).map Grid.toRows)
private def box30300_4_gram62_right : Option (Grid 12) := box30300_4_gram62_rightRows.map Grid.ofRows
private theorem box30300_4_gram62_right_eq : splitChild? row30300Orientation.signs box30300_4_gram62_run0 0 0 5 6 (113598683083198) true = box30300_4_gram62_right := by decide +kernel

private def box30300_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram62_left.bind (run row30300Orientation.signs 24 0xa36153613160316543926052506153a853986052a6b1a36193615021316093b6216561546052b3613160618481548564))).map Grid.toRows)
private def box30300_4_gram63_run0 : Option (Grid 12) := box30300_4_gram63_run0Rows.map Grid.ofRows
private theorem box30300_4_gram63_run0_eq : (box30300_4_gram62_left.bind (run row30300Orientation.signs 24 0xa36153613160316543926052506153a853986052a6b1a36193615021316093b6216561546052b3613160618481548564)) = box30300_4_gram63_run0 := by decide +kernel

private theorem box30300_4_gram63_run : box30300_4_gram62_left.bind (run row30300Orientation.signs 24 0xa36153613160316543926052506153a853986052a6b1a36193615021316093b6216561546052b3613160618481548564) = box30300_4_gram63_run0 :=
  box30300_4_gram63_run0_eq

private def box30300_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram63_run0 0 0 4 5 (82437169621594) false).map Grid.toRows)
private def box30300_4_gram63_left : Option (Grid 12) := box30300_4_gram63_leftRows.map Grid.ofRows
private theorem box30300_4_gram63_left_eq : splitChild? row30300Orientation.signs box30300_4_gram63_run0 0 0 4 5 (82437169621594) false = box30300_4_gram63_left := by decide +kernel

private def box30300_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram63_run0 0 0 4 5 (82437169621594) true).map Grid.toRows)
private def box30300_4_gram63_right : Option (Grid 12) := box30300_4_gram63_rightRows.map Grid.ofRows
private theorem box30300_4_gram63_right_eq : splitChild? row30300Orientation.signs box30300_4_gram63_run0 0 0 4 5 (82437169621594) true = box30300_4_gram63_right := by decide +kernel

private def box30300_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram63_left.bind (run row30300Orientation.signs 17 0x321032a8a3b731a6a195ba85a685b385a28582652165b5948564a954a25491546154))).map Grid.toRows)
private def box30300_4_gram64_run0 : Option (Grid 12) := box30300_4_gram64_run0Rows.map Grid.ofRows
private theorem box30300_4_gram64_run0_eq : (box30300_4_gram63_left.bind (run row30300Orientation.signs 17 0x321032a8a3b731a6a195ba85a685b385a28582652165b5948564a954a25491546154)) = box30300_4_gram64_run0 := by decide +kernel

private theorem box30300_4_gram64_run : box30300_4_gram63_left.bind (run row30300Orientation.signs 17 0x321032a8a3b731a6a195ba85a685b385a28582652165b5948564a954a25491546154) = box30300_4_gram64_run0 :=
  box30300_4_gram64_run0_eq

def box30300_4_gram64 : Tree 12 := .close 17 0x321032a8a3b731a6a195ba85a685b385a28582652165b5948564a954a25491546154
private theorem box30300_4_gram64_checked : box30300_4_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram64_run (by decide +kernel)

private def box30300_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram63_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b385a36575a4815474a343825362ba61a3613160321063a8b598a195a685746582653165216598648564a954a654965491546154))).map Grid.toRows)
private def box30300_4_gram65_run0 : Option (Grid 12) := box30300_4_gram65_run0Rows.map Grid.ofRows
private theorem box30300_4_gram65_run0_eq : (box30300_4_gram63_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b385a36575a4815474a343825362ba61a3613160321063a8b598a195a685746582653165216598648564a954a654965491546154)) = box30300_4_gram65_run0 := by decide +kernel

private theorem box30300_4_gram65_run : box30300_4_gram63_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b385a36575a4815474a343825362ba61a3613160321063a8b598a195a685746582653165216598648564a954a654965491546154) = box30300_4_gram65_run0 :=
  box30300_4_gram65_run0_eq

def box30300_4_gram65 : Tree 12 := .close 32 0x32103298319893b7b3a797b5b385a36575a4815474a343825362ba61a3613160321063a8b598a195a685746582653165216598648564a954a654965491546154
private theorem box30300_4_gram65_checked : box30300_4_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram63_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram65_run (by decide +kernel)

def box30300_4_gram63 : Tree 12 := .split 24 0xa36153613160316543926052506153a853986052a6b1a36193615021316093b6216561546052b3613160618481548564 4 5 (82437169621594) box30300_4_gram64 box30300_4_gram65
private theorem box30300_4_gram63_checked : box30300_4_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram62_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram63_run box30300_4_gram63_left_eq box30300_4_gram63_right_eq box30300_4_gram64_checked box30300_4_gram65_checked

private def box30300_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram62_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b361a36131603196605293b7b3a750636052b361a36150636052316090635063605250636052506360525063605297b55063536075ba96b863a853a853986052a6b1ba61a361936150613160b594b1946184b8648154b29885b693b6b4658265b16598648564a654965460525061))).map Grid.toRows)
private def box30300_4_gram66_run0 : Option (Grid 12) := box30300_4_gram66_run0Rows.map Grid.ofRows
private theorem box30300_4_gram66_run0_eq : (box30300_4_gram62_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b361a36131603196605293b7b3a750636052b361a36150636052316090635063605250636052506360525063605297b55063536075ba96b863a853a853986052a6b1ba61a361936150613160b594b1946184b8648154b29885b693b6b4658265b16598648564a654965460525061)) = box30300_4_gram66_run0 := by decide +kernel

private def box30300_4_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram66_run0.bind (run row30300Orientation.signs 25 0x93b7b3a7b361a36131603196605293b7b3a750636052b361a361506360523160906350636052506360525063605250636052))).map Grid.toRows)
private def box30300_4_gram66_run32 : Option (Grid 12) := box30300_4_gram66_run32Rows.map Grid.ofRows
private theorem box30300_4_gram66_run32_eq : (box30300_4_gram66_run0.bind (run row30300Orientation.signs 25 0x93b7b3a7b361a36131603196605293b7b3a750636052b361a361506360523160906350636052506360525063605250636052)) = box30300_4_gram66_run32 := by decide +kernel

private theorem box30300_4_gram66_run : box30300_4_gram62_right.bind (run row30300Orientation.signs 57 0x93b7b3a7b361a36131603196605293b7b3a750636052b361a36150636052316090635063605250636052506360525063605297b55063536075ba96b863a853a853986052a6b1ba61a361936150613160b594b1946184b8648154b29885b693b6b4658265b16598648564a654965460525061) = box30300_4_gram66_run32 :=
  run_from_eq row30300Orientation.signs 32 25 0x93b7b3a7b361a36131603196605293b7b3a750636052b361a36150636052316090635063605250636052506360525063605297b55063536075ba96b863a853a853986052a6b1ba61a361936150613160b594b1946184b8648154b29885b693b6b4658265b16598648564a654965460525061 box30300_4_gram66_run0_eq (box30300_4_gram66_run32_eq)

private def box30300_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram66_run32 0 0 4 5 (82437169621594) false).map Grid.toRows)
private def box30300_4_gram66_left : Option (Grid 12) := box30300_4_gram66_leftRows.map Grid.ofRows
private theorem box30300_4_gram66_left_eq : splitChild? row30300Orientation.signs box30300_4_gram66_run32 0 0 4 5 (82437169621594) false = box30300_4_gram66_left := by decide +kernel

private def box30300_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram66_run32 0 0 4 5 (82437169621594) true).map Grid.toRows)
private def box30300_4_gram66_right : Option (Grid 12) := box30300_4_gram66_rightRows.map Grid.ofRows
private theorem box30300_4_gram66_right_eq : splitChild? row30300Orientation.signs box30300_4_gram66_run32 0 0 4 5 (82437169621594) true = box30300_4_gram66_right := by decide +kernel

private def box30300_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram66_left.bind (run row30300Orientation.signs 29 0x9320329893b7b3a797b5a395b3859254906353629061321075ba93b742b6319697b5b385b26582652165b59498648564a9549654915461545361))).map Grid.toRows)
private def box30300_4_gram67_run0 : Option (Grid 12) := box30300_4_gram67_run0Rows.map Grid.ofRows
private theorem box30300_4_gram67_run0_eq : (box30300_4_gram66_left.bind (run row30300Orientation.signs 29 0x9320329893b7b3a797b5a395b3859254906353629061321075ba93b742b6319697b5b385b26582652165b59498648564a9549654915461545361)) = box30300_4_gram67_run0 := by decide +kernel

private theorem box30300_4_gram67_run : box30300_4_gram66_left.bind (run row30300Orientation.signs 29 0x9320329893b7b3a797b5a395b3859254906353629061321075ba93b742b6319697b5b385b26582652165b59498648564a9549654915461545361) = box30300_4_gram67_run0 :=
  box30300_4_gram67_run0_eq

def box30300_4_gram67 : Tree 12 := .close 29 0x9320329893b7b3a797b5a395b3859254906353629061321075ba93b742b6319697b5b385b26582652165b59498648564a9549654915461545361
private theorem box30300_4_gram67_checked : box30300_4_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram66_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram67_run (by decide +kernel)

private def box30300_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram66_right.bind (run row30300Orientation.signs 32 0xa9739763a9535362973276b19761936131607130321063a853a872a8a3b793b772b63196709697b576a571a5a195a685b38532652165b594b19461848564a954a6549654a2549154815453619061))).map Grid.toRows)
private def box30300_4_gram68_run0 : Option (Grid 12) := box30300_4_gram68_run0Rows.map Grid.ofRows
private theorem box30300_4_gram68_run0_eq : (box30300_4_gram66_right.bind (run row30300Orientation.signs 32 0xa9739763a9535362973276b19761936131607130321063a853a872a8a3b793b772b63196709697b576a571a5a195a685b38532652165b594b19461848564a954a6549654a2549154815453619061)) = box30300_4_gram68_run0 := by decide +kernel

private def box30300_4_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram68_run0.bind (run row30300Orientation.signs 7 0xa9739763a9535362973276b19761))).map Grid.toRows)
private def box30300_4_gram68_run32 : Option (Grid 12) := box30300_4_gram68_run32Rows.map Grid.ofRows
private theorem box30300_4_gram68_run32_eq : (box30300_4_gram68_run0.bind (run row30300Orientation.signs 7 0xa9739763a9535362973276b19761)) = box30300_4_gram68_run32 := by decide +kernel

private theorem box30300_4_gram68_run : box30300_4_gram66_right.bind (run row30300Orientation.signs 39 0xa9739763a9535362973276b19761936131607130321063a853a872a8a3b793b772b63196709697b576a571a5a195a685b38532652165b594b19461848564a954a6549654a2549154815453619061) = box30300_4_gram68_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0xa9739763a9535362973276b19761936131607130321063a853a872a8a3b793b772b63196709697b576a571a5a195a685b38532652165b594b19461848564a954a6549654a2549154815453619061 box30300_4_gram68_run0_eq (box30300_4_gram68_run32_eq)

def box30300_4_gram68 : Tree 12 := .close 39 0xa9739763a9535362973276b19761936131607130321063a853a872a8a3b793b772b63196709697b576a571a5a195a685b38532652165b594b19461848564a954a6549654a2549154815453619061
private theorem box30300_4_gram68_checked : box30300_4_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram68_run (by decide +kernel)

def box30300_4_gram66 : Tree 12 := .split 57 0x93b7b3a7b361a36131603196605293b7b3a750636052b361a36150636052316090635063605250636052506360525063605297b55063536075ba96b863a853a853986052a6b1ba61a361936150613160b594b1946184b8648154b29885b693b6b4658265b16598648564a654965460525061 4 5 (82437169621594) box30300_4_gram67 box30300_4_gram68
private theorem box30300_4_gram66_checked : box30300_4_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram62_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram66_run box30300_4_gram66_left_eq box30300_4_gram66_right_eq box30300_4_gram67_checked box30300_4_gram68_checked

def box30300_4_gram62 : Tree 12 := .split 8 0xb3618196b194a195b465a95496549154 5 6 (113598683083198) box30300_4_gram63 box30300_4_gram66
private theorem box30300_4_gram62_checked : box30300_4_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram58_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram62_run box30300_4_gram62_left_eq box30300_4_gram62_right_eq box30300_4_gram63_checked box30300_4_gram66_checked

def box30300_4_gram58 : Tree 12 := .split 0 0x0 4 5 (76570603285805) box30300_4_gram59 box30300_4_gram62
private theorem box30300_4_gram58_checked : box30300_4_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram57_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram58_run box30300_4_gram58_left_eq box30300_4_gram58_right_eq box30300_4_gram59_checked box30300_4_gram62_checked

private def box30300_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram57_right.bind (run row30300Orientation.signs 32 0xb3a7506343926052a361936031605063605250636052618450636052506360525063a94290619051536075ba96b863a853a853988196a2659864ba61b561a3619361316096b893b8a685b1946184b8649864815485b68196b465b1658564a6549654506260525061))).map Grid.toRows)
private def box30300_4_gram69_run0 : Option (Grid 12) := box30300_4_gram69_run0Rows.map Grid.ofRows
private theorem box30300_4_gram69_run0_eq : (box30300_4_gram57_right.bind (run row30300Orientation.signs 32 0xb3a7506343926052a361936031605063605250636052618450636052506360525063a94290619051536075ba96b863a853a853988196a2659864ba61b561a3619361316096b893b8a685b1946184b8649864815485b68196b465b1658564a6549654506260525061)) = box30300_4_gram69_run0 := by decide +kernel

private def box30300_4_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram69_run0.bind (run row30300Orientation.signs 20 0xb3a7506343926052a361936031605063605250636052618450636052506360525063a94290619051))).map Grid.toRows)
private def box30300_4_gram69_run32 : Option (Grid 12) := box30300_4_gram69_run32Rows.map Grid.ofRows
private theorem box30300_4_gram69_run32_eq : (box30300_4_gram69_run0.bind (run row30300Orientation.signs 20 0xb3a7506343926052a361936031605063605250636052618450636052506360525063a94290619051)) = box30300_4_gram69_run32 := by decide +kernel

private theorem box30300_4_gram69_run : box30300_4_gram57_right.bind (run row30300Orientation.signs 52 0xb3a7506343926052a361936031605063605250636052618450636052506360525063a94290619051536075ba96b863a853a853988196a2659864ba61b561a3619361316096b893b8a685b1946184b8649864815485b68196b465b1658564a6549654506260525061) = box30300_4_gram69_run32 :=
  run_from_eq row30300Orientation.signs 32 20 0xb3a7506343926052a361936031605063605250636052618450636052506360525063a94290619051536075ba96b863a853a853988196a2659864ba61b561a3619361316096b893b8a685b1946184b8649864815485b68196b465b1658564a6549654506260525061 box30300_4_gram69_run0_eq (box30300_4_gram69_run32_eq)

private def box30300_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram69_run32 0 0 4 5 (76570603285805) false).map Grid.toRows)
private def box30300_4_gram69_left : Option (Grid 12) := box30300_4_gram69_leftRows.map Grid.ofRows
private theorem box30300_4_gram69_left_eq : splitChild? row30300Orientation.signs box30300_4_gram69_run32 0 0 4 5 (76570603285805) false = box30300_4_gram69_left := by decide +kernel

private def box30300_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram69_run32 0 0 4 5 (76570603285805) true).map Grid.toRows)
private def box30300_4_gram69_right : Option (Grid 12) := box30300_4_gram69_rightRows.map Grid.ofRows
private theorem box30300_4_gram69_right_eq : splitChild? row30300Orientation.signs box30300_4_gram69_run32 0 0 4 5 (76570603285805) true = box30300_4_gram69_right := by decide +kernel

private def box30300_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram69_left.bind (run row30300Orientation.signs 32 0x9630639893b7b3a7a39598646052b3619361906153419760316043b996b863a893b7b3a7709697b531b56184986470835063605276a1b561b361a361936190615341a631316096b863a853a88196809631b571a5a195a685618498648564a95496549154815450636052b36190615341))).map Grid.toRows)
private def box30300_4_gram70_run0 : Option (Grid 12) := box30300_4_gram70_run0Rows.map Grid.ofRows
private theorem box30300_4_gram70_run0_eq : (box30300_4_gram69_left.bind (run row30300Orientation.signs 32 0x9630639893b7b3a7a39598646052b3619361906153419760316043b996b863a893b7b3a7709697b531b56184986470835063605276a1b561b361a361936190615341a631316096b863a853a88196809631b571a5a195a685618498648564a95496549154815450636052b36190615341)) = box30300_4_gram70_run0 := by decide +kernel

private def box30300_4_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram70_run0.bind (run row30300Orientation.signs 24 0x9630639893b7b3a7a39598646052b3619361906153419760316043b996b863a893b7b3a7709697b531b5618498647083))).map Grid.toRows)
private def box30300_4_gram70_run32 : Option (Grid 12) := box30300_4_gram70_run32Rows.map Grid.ofRows
private theorem box30300_4_gram70_run32_eq : (box30300_4_gram70_run0.bind (run row30300Orientation.signs 24 0x9630639893b7b3a7a39598646052b3619361906153419760316043b996b863a893b7b3a7709697b531b5618498647083)) = box30300_4_gram70_run32 := by decide +kernel

private theorem box30300_4_gram70_run : box30300_4_gram69_left.bind (run row30300Orientation.signs 56 0x9630639893b7b3a7a39598646052b3619361906153419760316043b996b863a893b7b3a7709697b531b56184986470835063605276a1b561b361a361936190615341a631316096b863a853a88196809631b571a5a195a685618498648564a95496549154815450636052b36190615341) = box30300_4_gram70_run32 :=
  run_from_eq row30300Orientation.signs 32 24 0x9630639893b7b3a7a39598646052b3619361906153419760316043b996b863a893b7b3a7709697b531b56184986470835063605276a1b561b361a361936190615341a631316096b863a853a88196809631b571a5a195a685618498648564a95496549154815450636052b36190615341 box30300_4_gram70_run0_eq (box30300_4_gram70_run32_eq)

def box30300_4_gram70 : Tree 12 := .close 56 0x9630639893b7b3a7a39598646052b3619361906153419760316043b996b863a893b7b3a7709697b531b56184986470835063605276a1b561b361a361936190615341a631316096b863a853a88196809631b571a5a195a685618498648564a95496549154815450636052b36190615341
private theorem box30300_4_gram70_checked : box30300_4_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram69_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram70_run (by decide +kernel)

private def box30300_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram69_right.bind (run row30300Orientation.signs 8 0x93b7b3a797b5ba85b385b56485645341))).map Grid.toRows)
private def box30300_4_gram71_run0 : Option (Grid 12) := box30300_4_gram71_run0Rows.map Grid.ofRows
private theorem box30300_4_gram71_run0_eq : (box30300_4_gram69_right.bind (run row30300Orientation.signs 8 0x93b7b3a797b5ba85b385b56485645341)) = box30300_4_gram71_run0 := by decide +kernel

private theorem box30300_4_gram71_run : box30300_4_gram69_right.bind (run row30300Orientation.signs 8 0x93b7b3a797b5ba85b385b56485645341) = box30300_4_gram71_run0 :=
  box30300_4_gram71_run0_eq

def box30300_4_gram71 : Tree 12 := .close 8 0x93b7b3a797b5ba85b385b56485645341
private theorem box30300_4_gram71_checked : box30300_4_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram69_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram71_run (by decide +kernel)

def box30300_4_gram69 : Tree 12 := .split 52 0xb3a7506343926052a361936031605063605250636052618450636052506360525063a94290619051536075ba96b863a853a853988196a2659864ba61b561a3619361316096b893b8a685b1946184b8649864815485b68196b465b1658564a6549654506260525061 4 5 (76570603285805) box30300_4_gram70 box30300_4_gram71
private theorem box30300_4_gram69_checked : box30300_4_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram57_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram69_run box30300_4_gram69_left_eq box30300_4_gram69_right_eq box30300_4_gram70_checked box30300_4_gram71_checked

def box30300_4_gram57 : Tree 12 := .split 5 0x31202154a94121949154 5 6 (121764034262143) box30300_4_gram58 box30300_4_gram69
private theorem box30300_4_gram57_checked : box30300_4_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram57_run box30300_4_gram57_left_eq box30300_4_gram57_right_eq box30300_4_gram58_checked box30300_4_gram69_checked

private def box30300_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram56_right.bind (run row30300Orientation.signs 10 0x60528196b594b194b864b4652194a65496549154))).map Grid.toRows)
private def box30300_4_gram72_run0 : Option (Grid 12) := box30300_4_gram72_run0Rows.map Grid.ofRows
private theorem box30300_4_gram72_run0_eq : (box30300_4_gram56_right.bind (run row30300Orientation.signs 10 0x60528196b594b194b864b4652194a65496549154)) = box30300_4_gram72_run0 := by decide +kernel

private theorem box30300_4_gram72_run : box30300_4_gram56_right.bind (run row30300Orientation.signs 10 0x60528196b594b194b864b4652194a65496549154) = box30300_4_gram72_run0 :=
  box30300_4_gram72_run0_eq

private def box30300_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram72_run0 0 0 5 6 (121764034262143) false).map Grid.toRows)
private def box30300_4_gram72_left : Option (Grid 12) := box30300_4_gram72_leftRows.map Grid.ofRows
private theorem box30300_4_gram72_left_eq : splitChild? row30300Orientation.signs box30300_4_gram72_run0 0 0 5 6 (121764034262143) false = box30300_4_gram72_left := by decide +kernel

private def box30300_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram72_run0 0 0 5 6 (121764034262143) true).map Grid.toRows)
private def box30300_4_gram72_right : Option (Grid 12) := box30300_4_gram72_rightRows.map Grid.ofRows
private theorem box30300_4_gram72_right_eq : splitChild? row30300Orientation.signs box30300_4_gram72_run0 0 0 5 6 (121764034262143) true = box30300_4_gram72_right := by decide +kernel

private def box30300_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram72_left.bind (run row30300Orientation.signs 12 0x75baa942ba6193b8a265a6b1b36131603120b16521658564))).map Grid.toRows)
private def box30300_4_gram73_run0 : Option (Grid 12) := box30300_4_gram73_run0Rows.map Grid.ofRows
private theorem box30300_4_gram73_run0_eq : (box30300_4_gram72_left.bind (run row30300Orientation.signs 12 0x75baa942ba6193b8a265a6b1b36131603120b16521658564)) = box30300_4_gram73_run0 := by decide +kernel

private theorem box30300_4_gram73_run : box30300_4_gram72_left.bind (run row30300Orientation.signs 12 0x75baa942ba6193b8a265a6b1b36131603120b16521658564) = box30300_4_gram73_run0 :=
  box30300_4_gram73_run0_eq

private def box30300_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram73_run0 0 0 4 5 (100036868628963) false).map Grid.toRows)
private def box30300_4_gram73_left : Option (Grid 12) := box30300_4_gram73_leftRows.map Grid.ofRows
private theorem box30300_4_gram73_left_eq : splitChild? row30300Orientation.signs box30300_4_gram73_run0 0 0 4 5 (100036868628963) false = box30300_4_gram73_left := by decide +kernel

private def box30300_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram73_run0 0 0 4 5 (100036868628963) true).map Grid.toRows)
private def box30300_4_gram73_right : Option (Grid 12) := box30300_4_gram73_rightRows.map Grid.ofRows
private theorem box30300_4_gram73_right_eq : splitChild? row30300Orientation.signs box30300_4_gram73_run0 0 0 4 5 (100036868628963) true = box30300_4_gram73_right := by decide +kernel

private def box30300_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram73_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052a6b176a1b361a361906150619760316075ba93b7b3a73196709697b571a5216575a461846052a6b176a1ba61b361a361906150619051316075ba96b863a893b7b3a7819697b571a5746575a46184986443926052a6b1ba61b361a36193615061316075ba96b88196a19574658265b594b194618498648564a954965491548154))).map Grid.toRows)
private def box30300_4_gram74_run0 : Option (Grid 12) := box30300_4_gram74_run0Rows.map Grid.ofRows
private theorem box30300_4_gram74_run0_eq : (box30300_4_gram73_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052a6b176a1b361a361906150619760316075ba93b7b3a73196709697b571a5216575a461846052a6b176a1ba61b361a361906150619051316075ba96b863a893b7b3a7819697b571a5746575a46184986443926052a6b1ba61b361a36193615061316075ba96b88196a19574658265b594b194618498648564a954965491548154)) = box30300_4_gram74_run0 := by decide +kernel

private def box30300_4_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram74_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052a6b176a1b361a361906150619760316075ba93b7b3a73196709697b571a5216575a461846052a6b176a1ba61b361a361906150619051316075ba96b863a893b7))).map Grid.toRows)
private def box30300_4_gram74_run32 : Option (Grid 12) := box30300_4_gram74_run32Rows.map Grid.ofRows
private theorem box30300_4_gram74_run32_eq : (box30300_4_gram74_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052a6b176a1b361a361906150619760316075ba93b7b3a73196709697b571a5216575a461846052a6b176a1ba61b361a361906150619051316075ba96b863a893b7)) = box30300_4_gram74_run32 := by decide +kernel

private def box30300_4_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram74_run32.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052))).map Grid.toRows)
private def box30300_4_gram74_run64 : Option (Grid 12) := box30300_4_gram74_run64Rows.map Grid.ofRows
private theorem box30300_4_gram74_run64_eq : (box30300_4_gram74_run32.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052)) = box30300_4_gram74_run64 := by decide +kernel

private def box30300_4_gram74_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram74_run64.bind (run row30300Orientation.signs 9 0x93b7b3a7a395b38593548593439243825362))).map Grid.toRows)
private def box30300_4_gram74_run96 : Option (Grid 12) := box30300_4_gram74_run96Rows.map Grid.ofRows
private theorem box30300_4_gram74_run96_eq : (box30300_4_gram74_run64.bind (run row30300Orientation.signs 9 0x93b7b3a7a395b38593548593439243825362)) = box30300_4_gram74_run96 := by decide +kernel

private theorem box30300_4_gram74_run : box30300_4_gram73_left.bind (run row30300Orientation.signs 105 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052a6b176a1b361a361906150619760316075ba93b7b3a73196709697b571a5216575a461846052a6b176a1ba61b361a361906150619051316075ba96b863a893b7b3a7819697b571a5746575a46184986443926052a6b1ba61b361a36193615061316075ba96b88196a19574658265b594b194618498648564a954965491548154) = box30300_4_gram74_run96 :=
  run_from_eq row30300Orientation.signs 32 73 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052a6b176a1b361a361906150619760316075ba93b7b3a73196709697b571a5216575a461846052a6b176a1ba61b361a361906150619051316075ba96b863a893b7b3a7819697b571a5746575a46184986443926052a6b1ba61b361a36193615061316075ba96b88196a19574658265b594b194618498648564a954965491548154 box30300_4_gram74_run0_eq (run_from_eq row30300Orientation.signs 32 41 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052a6b176a1b361a361906150619760316075ba93b7b3a73196709697b571a5216575a461846052a6b176a1ba61b361a361906150619051316075ba96b863a893b7 box30300_4_gram74_run32_eq (run_from_eq row30300Orientation.signs 32 9 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052 box30300_4_gram74_run64_eq (box30300_4_gram74_run96_eq)))

def box30300_4_gram74 : Tree 12 := .close 105 0x93b7b3a7a395b385935485934392438253629732936132903160539893b7b3a73196a3956184986472639063536276b19761b3619361906131607130321063a893b753b7b3a781963196709671a590636052a6b176a1b361a361906150619760316075ba93b7b3a73196709697b571a5216575a461846052a6b176a1ba61b361a361906150619051316075ba96b863a893b7b3a7819697b571a5746575a46184986443926052a6b1ba61b361a36193615061316075ba96b88196a19574658265b594b194618498648564a954965491548154
private theorem box30300_4_gram74_checked : box30300_4_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram73_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram74_run (by decide +kernel)

private def box30300_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram73_right.bind (run row30300Orientation.signs 31 0x3210329893b731a798b621b671a682967196a37697b576a571a5a195a985a685b385b2859285b865826561849864b56485645364a9549654915481546154))).map Grid.toRows)
private def box30300_4_gram75_run0 : Option (Grid 12) := box30300_4_gram75_run0Rows.map Grid.ofRows
private theorem box30300_4_gram75_run0_eq : (box30300_4_gram73_right.bind (run row30300Orientation.signs 31 0x3210329893b731a798b621b671a682967196a37697b576a571a5a195a985a685b385b2859285b865826561849864b56485645364a9549654915481546154)) = box30300_4_gram75_run0 := by decide +kernel

private theorem box30300_4_gram75_run : box30300_4_gram73_right.bind (run row30300Orientation.signs 31 0x3210329893b731a798b621b671a682967196a37697b576a571a5a195a985a685b385b2859285b865826561849864b56485645364a9549654915481546154) = box30300_4_gram75_run0 :=
  box30300_4_gram75_run0_eq

def box30300_4_gram75 : Tree 12 := .close 31 0x3210329893b731a798b621b671a682967196a37697b576a571a5a195a985a685b385b2859285b865826561849864b56485645364a9549654915481546154
private theorem box30300_4_gram75_checked : box30300_4_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram73_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram75_run (by decide +kernel)

def box30300_4_gram73 : Tree 12 := .split 12 0x75baa942ba6193b8a265a6b1b36131603120b16521658564 4 5 (100036868628963) box30300_4_gram74 box30300_4_gram75
private theorem box30300_4_gram73_checked : box30300_4_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram72_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram73_run box30300_4_gram73_left_eq box30300_4_gram73_right_eq box30300_4_gram74_checked box30300_4_gram75_checked

private def box30300_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram72_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_4_gram76_run0 : Option (Grid 12) := box30300_4_gram76_run0Rows.map Grid.ofRows
private theorem box30300_4_gram76_run0_eq : (box30300_4_gram72_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_4_gram76_run0 := by decide +kernel

private theorem box30300_4_gram76_run : box30300_4_gram72_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_4_gram76_run0 :=
  box30300_4_gram76_run0_eq

def box30300_4_gram76 : Tree 12 := .close 1 0x6054
private theorem box30300_4_gram76_checked : box30300_4_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram72_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram76_run (by decide +kernel)

def box30300_4_gram72 : Tree 12 := .split 10 0x60528196b594b194b864b4652194a65496549154 5 6 (121764034262143) box30300_4_gram73 box30300_4_gram76
private theorem box30300_4_gram72_checked : box30300_4_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram56_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram72_run box30300_4_gram72_left_eq box30300_4_gram72_right_eq box30300_4_gram73_checked box30300_4_gram76_checked

def box30300_4_gram56 : Tree 12 := .split 0 0x0 4 5 (88303735957384) box30300_4_gram57 box30300_4_gram72
private theorem box30300_4_gram56_checked : box30300_4_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram55_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram56_run box30300_4_gram56_left_eq box30300_4_gram56_right_eq box30300_4_gram57_checked box30300_4_gram72_checked

private def box30300_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram55_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_4_gram77_run0 : Option (Grid 12) := box30300_4_gram77_run0Rows.map Grid.ofRows
private theorem box30300_4_gram77_run0_eq : (box30300_4_gram55_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_4_gram77_run0 := by decide +kernel

private theorem box30300_4_gram77_run : box30300_4_gram55_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_4_gram77_run0 :=
  box30300_4_gram77_run0_eq

def box30300_4_gram77 : Tree 12 := .close 1 0xb465
private theorem box30300_4_gram77_checked : box30300_4_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram77_run (by decide +kernel)

def box30300_4_gram55 : Tree 12 := .split 0 0x0 5 6 (138094736620032) box30300_4_gram56 box30300_4_gram77
private theorem box30300_4_gram55_checked : box30300_4_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram49_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram55_run box30300_4_gram55_left_eq box30300_4_gram55_right_eq box30300_4_gram56_checked box30300_4_gram77_checked

def box30300_4_gram49 : Tree 12 := .split 3 0x85b660525061 4 5 (64837470614226) box30300_4_gram50 box30300_4_gram55
theorem box30300_4_gram49_checked : box30300_4_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram49_run box30300_4_gram49_left_eq box30300_4_gram49_right_eq box30300_4_gram50_checked box30300_4_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
