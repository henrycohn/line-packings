module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram42_right.bind (run row30129Orientation.signs 3 0xa285b1858652))).map Grid.toRows)
private def box30129_15_gram44_run0 : Option (Grid 12) := box30129_15_gram44_run0Rows.map Grid.ofRows
private theorem box30129_15_gram44_run0_eq : (box30129_15_gram42_right.bind (run row30129Orientation.signs 3 0xa285b1858652)) = box30129_15_gram44_run0 := by decide +kernel

private theorem box30129_15_gram44_run : box30129_15_gram42_right.bind (run row30129Orientation.signs 3 0xa285b1858652) = box30129_15_gram44_run0 :=
  box30129_15_gram44_run0_eq

private def box30129_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram44_run0 0 0 4 5 (96400643942885) false).map Grid.toRows)
private def box30129_15_gram44_left : Option (Grid 12) := box30129_15_gram44_leftRows.map Grid.ofRows
private theorem box30129_15_gram44_left_eq : splitChild? row30129Orientation.signs box30129_15_gram44_run0 0 0 4 5 (96400643942885) false = box30129_15_gram44_left := by decide +kernel

private def box30129_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram44_run0 0 0 4 5 (96400643942885) true).map Grid.toRows)
private def box30129_15_gram44_right : Option (Grid 12) := box30129_15_gram44_rightRows.map Grid.ofRows
private theorem box30129_15_gram44_right_eq : splitChild? row30129Orientation.signs box30129_15_gram44_run0 0 0 4 5 (96400643942885) true = box30129_15_gram44_right := by decide +kernel

private def box30129_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram44_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_15_gram45_run0 : Option (Grid 12) := box30129_15_gram45_run0Rows.map Grid.ofRows
private theorem box30129_15_gram45_run0_eq : (box30129_15_gram44_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_15_gram45_run0 := by decide +kernel

private theorem box30129_15_gram45_run : box30129_15_gram44_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_15_gram45_run0 :=
  box30129_15_gram45_run0_eq

private def box30129_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram45_run0 0 0 2 8 (-159274720698590) false).map Grid.toRows)
private def box30129_15_gram45_left : Option (Grid 12) := box30129_15_gram45_leftRows.map Grid.ofRows
private theorem box30129_15_gram45_left_eq : splitChild? row30129Orientation.signs box30129_15_gram45_run0 0 0 2 8 (-159274720698590) false = box30129_15_gram45_left := by decide +kernel

private def box30129_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram45_run0 0 0 2 8 (-159274720698590) true).map Grid.toRows)
private def box30129_15_gram45_right : Option (Grid 12) := box30129_15_gram45_rightRows.map Grid.ofRows
private theorem box30129_15_gram45_right_eq : splitChild? row30129Orientation.signs box30129_15_gram45_run0 0 0 2 8 (-159274720698590) true = box30129_15_gram45_right := by decide +kernel

private def box30129_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram45_left.bind (run row30129Orientation.signs 10 0x615221544251219442b8b2a8b265a68265828652))).map Grid.toRows)
private def box30129_15_gram46_run0 : Option (Grid 12) := box30129_15_gram46_run0Rows.map Grid.ofRows
private theorem box30129_15_gram46_run0_eq : (box30129_15_gram45_left.bind (run row30129Orientation.signs 10 0x615221544251219442b8b2a8b265a68265828652)) = box30129_15_gram46_run0 := by decide +kernel

private theorem box30129_15_gram46_run : box30129_15_gram45_left.bind (run row30129Orientation.signs 10 0x615221544251219442b8b2a8b265a68265828652) = box30129_15_gram46_run0 :=
  box30129_15_gram46_run0_eq

private def box30129_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram46_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram46_left : Option (Grid 12) := box30129_15_gram46_leftRows.map Grid.ofRows
private theorem box30129_15_gram46_left_eq : splitChild? row30129Orientation.signs box30129_15_gram46_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram46_left := by decide +kernel

private def box30129_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram46_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram46_right : Option (Grid 12) := box30129_15_gram46_rightRows.map Grid.ofRows
private theorem box30129_15_gram46_right_eq : splitChild? row30129Orientation.signs box30129_15_gram46_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram46_right := by decide +kernel

private def box30129_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram46_left.bind (run row30129Orientation.signs 32 0xa6b864b842b886b561b572a575a472647654a465b265658286526152a6b864b842b886b572a5a68575646582865286b564b56582645186b561b5b19461b8b5a8b2a864b581b5b485a285b185))).map Grid.toRows)
private def box30129_15_gram47_run0 : Option (Grid 12) := box30129_15_gram47_run0Rows.map Grid.ofRows
private theorem box30129_15_gram47_run0_eq : (box30129_15_gram46_left.bind (run row30129Orientation.signs 32 0xa6b864b842b886b561b572a575a472647654a465b265658286526152a6b864b842b886b572a5a68575646582865286b564b56582645186b561b5b19461b8b5a8b2a864b581b5b485a285b185)) = box30129_15_gram47_run0 := by decide +kernel

private def box30129_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram47_run0.bind (run row30129Orientation.signs 6 0xa6b864b842b886b561b572a5))).map Grid.toRows)
private def box30129_15_gram47_run32 : Option (Grid 12) := box30129_15_gram47_run32Rows.map Grid.ofRows
private theorem box30129_15_gram47_run32_eq : (box30129_15_gram47_run0.bind (run row30129Orientation.signs 6 0xa6b864b842b886b561b572a5)) = box30129_15_gram47_run32 := by decide +kernel

private theorem box30129_15_gram47_run : box30129_15_gram46_left.bind (run row30129Orientation.signs 38 0xa6b864b842b886b561b572a575a472647654a465b265658286526152a6b864b842b886b572a5a68575646582865286b564b56582645186b561b5b19461b8b5a8b2a864b581b5b485a285b185) = box30129_15_gram47_run32 :=
  run_from_eq row30129Orientation.signs 32 6 0xa6b864b842b886b561b572a575a472647654a465b265658286526152a6b864b842b886b572a5a68575646582865286b564b56582645186b561b5b19461b8b5a8b2a864b581b5b485a285b185 box30129_15_gram47_run0_eq (box30129_15_gram47_run32_eq)

private def box30129_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram47_run32 0 0 4 5 (85959517215219) false).map Grid.toRows)
private def box30129_15_gram47_left : Option (Grid 12) := box30129_15_gram47_leftRows.map Grid.ofRows
private theorem box30129_15_gram47_left_eq : splitChild? row30129Orientation.signs box30129_15_gram47_run32 0 0 4 5 (85959517215219) false = box30129_15_gram47_left := by decide +kernel

private def box30129_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram47_run32 0 0 4 5 (85959517215219) true).map Grid.toRows)
private def box30129_15_gram47_right : Option (Grid 12) := box30129_15_gram47_rightRows.map Grid.ofRows
private theorem box30129_15_gram47_right_eq : splitChild? row30129Orientation.signs box30129_15_gram47_run32 0 0 4 5 (85959517215219) true = box30129_15_gram47_right := by decide +kernel

private def box30129_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram47_left.bind (run row30129Orientation.signs 25 0x5041502140212170712072107195406575a470636052408150615041a4656073406280526052502164b57654215464514251))).map Grid.toRows)
private def box30129_15_gram48_run0 : Option (Grid 12) := box30129_15_gram48_run0Rows.map Grid.ofRows
private theorem box30129_15_gram48_run0_eq : (box30129_15_gram47_left.bind (run row30129Orientation.signs 25 0x5041502140212170712072107195406575a470636052408150615041a4656073406280526052502164b57654215464514251)) = box30129_15_gram48_run0 := by decide +kernel

private theorem box30129_15_gram48_run : box30129_15_gram47_left.bind (run row30129Orientation.signs 25 0x5041502140212170712072107195406575a470636052408150615041a4656073406280526052502164b57654215464514251) = box30129_15_gram48_run0 :=
  box30129_15_gram48_run0_eq

def box30129_15_gram48 : Tree 12 := .close 25 0x5041502140212170712072107195406575a470636052408150615041a4656073406280526052502164b57654215464514251
private theorem box30129_15_gram48_checked : box30129_15_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram48_run (by decide +kernel)

private def box30129_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram47_right.bind (run row30129Orientation.signs 29 0x217021607120721061b57195608575a4b19460737063508280628052605276425061502164b561b5b485b1947264915421546073764264514251))).map Grid.toRows)
private def box30129_15_gram49_run0 : Option (Grid 12) := box30129_15_gram49_run0Rows.map Grid.ofRows
private theorem box30129_15_gram49_run0_eq : (box30129_15_gram47_right.bind (run row30129Orientation.signs 29 0x217021607120721061b57195608575a4b19460737063508280628052605276425061502164b561b5b485b1947264915421546073764264514251)) = box30129_15_gram49_run0 := by decide +kernel

private theorem box30129_15_gram49_run : box30129_15_gram47_right.bind (run row30129Orientation.signs 29 0x217021607120721061b57195608575a4b19460737063508280628052605276425061502164b561b5b485b1947264915421546073764264514251) = box30129_15_gram49_run0 :=
  box30129_15_gram49_run0_eq

def box30129_15_gram49 : Tree 12 := .close 29 0x217021607120721061b57195608575a4b19460737063508280628052605276425061502164b561b5b485b1947264915421546073764264514251
private theorem box30129_15_gram49_checked : box30129_15_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram49_run (by decide +kernel)

def box30129_15_gram47 : Tree 12 := .split 38 0xa6b864b842b886b561b572a575a472647654a465b265658286526152a6b864b842b886b572a5a68575646582865286b564b56582645186b561b5b19461b8b5a8b2a864b581b5b485a285b185 4 5 (85959517215219) box30129_15_gram48 box30129_15_gram49
private theorem box30129_15_gram47_checked : box30129_15_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram47_run box30129_15_gram47_left_eq box30129_15_gram47_right_eq box30129_15_gram48_checked box30129_15_gram49_checked

private def box30129_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram46_right.bind (run row30129Orientation.signs 24 0x64b842b886b5b265658286b5658286b565828652312086b56582865286b5658261baa6b8b2a886b5ba85a685a2858652))).map Grid.toRows)
private def box30129_15_gram50_run0 : Option (Grid 12) := box30129_15_gram50_run0Rows.map Grid.ofRows
private theorem box30129_15_gram50_run0_eq : (box30129_15_gram46_right.bind (run row30129Orientation.signs 24 0x64b842b886b5b265658286b5658286b565828652312086b56582865286b5658261baa6b8b2a886b5ba85a685a2858652)) = box30129_15_gram50_run0 := by decide +kernel

private theorem box30129_15_gram50_run : box30129_15_gram46_right.bind (run row30129Orientation.signs 24 0x64b842b886b5b265658286b5658286b565828652312086b56582865286b5658261baa6b8b2a886b5ba85a685a2858652) = box30129_15_gram50_run0 :=
  box30129_15_gram50_run0_eq

private def box30129_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram50_run0 0 0 4 5 (85959517215219) false).map Grid.toRows)
private def box30129_15_gram50_left : Option (Grid 12) := box30129_15_gram50_leftRows.map Grid.ofRows
private theorem box30129_15_gram50_left_eq : splitChild? row30129Orientation.signs box30129_15_gram50_run0 0 0 4 5 (85959517215219) false = box30129_15_gram50_left := by decide +kernel

private def box30129_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram50_run0 0 0 4 5 (85959517215219) true).map Grid.toRows)
private def box30129_15_gram50_right : Option (Grid 12) := box30129_15_gram50_rightRows.map Grid.ofRows
private theorem box30129_15_gram50_right_eq : splitChild? row30129Orientation.signs box30129_15_gram50_run0 0 0 4 5 (85959517215219) true = box30129_15_gram50_right := by decide +kernel

private def box30129_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram50_left.bind (run row30129Orientation.signs 32 0x8652864265426451425121707120612072107063604260a1a071407160737063a16576546154605440624081645150415021a6b864b872a57195a6856085816575a471a461542154806286526152a05280526032408150213210a4854285a4658165215480524251))).map Grid.toRows)
private def box30129_15_gram51_run0 : Option (Grid 12) := box30129_15_gram51_run0Rows.map Grid.ofRows
private theorem box30129_15_gram51_run0_eq : (box30129_15_gram50_left.bind (run row30129Orientation.signs 32 0x8652864265426451425121707120612072107063604260a1a071407160737063a16576546154605440624081645150415021a6b864b872a57195a6856085816575a471a461542154806286526152a05280526032408150213210a4854285a4658165215480524251)) = box30129_15_gram51_run0 := by decide +kernel

private def box30129_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram51_run0.bind (run row30129Orientation.signs 20 0x8652864265426451425121707120612072107063604260a1a071407160737063a165765461546054))).map Grid.toRows)
private def box30129_15_gram51_run32 : Option (Grid 12) := box30129_15_gram51_run32Rows.map Grid.ofRows
private theorem box30129_15_gram51_run32_eq : (box30129_15_gram51_run0.bind (run row30129Orientation.signs 20 0x8652864265426451425121707120612072107063604260a1a071407160737063a165765461546054)) = box30129_15_gram51_run32 := by decide +kernel

private theorem box30129_15_gram51_run : box30129_15_gram50_left.bind (run row30129Orientation.signs 52 0x8652864265426451425121707120612072107063604260a1a071407160737063a16576546154605440624081645150415021a6b864b872a57195a6856085816575a471a461542154806286526152a05280526032408150213210a4854285a4658165215480524251) = box30129_15_gram51_run32 :=
  run_from_eq row30129Orientation.signs 32 20 0x8652864265426451425121707120612072107063604260a1a071407160737063a16576546154605440624081645150415021a6b864b872a57195a6856085816575a471a461542154806286526152a05280526032408150213210a4854285a4658165215480524251 box30129_15_gram51_run0_eq (box30129_15_gram51_run32_eq)

def box30129_15_gram51 : Tree 12 := .close 52 0x8652864265426451425121707120612072107063604260a1a071407160737063a16576546154605440624081645150415021a6b864b872a57195a6856085816575a471a461542154806286526152a05280526032408150213210a4854285a4658165215480524251
private theorem box30129_15_gram51_checked : box30129_15_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram51_run (by decide +kernel)

private def box30129_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram50_right.bind (run row30129Orientation.signs 32 0x724121707120721072a571957063764260a1a07175417120721070637642605172a5719575a460545042408164515041a465816561546582406261526451a6b864b886b5a6856085658280628652805260325021321042b886b5b2659154215465828652615250424251))).map Grid.toRows)
private def box30129_15_gram52_run0 : Option (Grid 12) := box30129_15_gram52_run0Rows.map Grid.ofRows
private theorem box30129_15_gram52_run0_eq : (box30129_15_gram50_right.bind (run row30129Orientation.signs 32 0x724121707120721072a571957063764260a1a07175417120721070637642605172a5719575a460545042408164515041a465816561546582406261526451a6b864b886b5a6856085658280628652805260325021321042b886b5b2659154215465828652615250424251)) = box30129_15_gram52_run0 := by decide +kernel

private def box30129_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram52_run0.bind (run row30129Orientation.signs 21 0x724121707120721072a571957063764260a1a07175417120721070637642605172a5719575a460545042))).map Grid.toRows)
private def box30129_15_gram52_run32 : Option (Grid 12) := box30129_15_gram52_run32Rows.map Grid.ofRows
private theorem box30129_15_gram52_run32_eq : (box30129_15_gram52_run0.bind (run row30129Orientation.signs 21 0x724121707120721072a571957063764260a1a07175417120721070637642605172a5719575a460545042)) = box30129_15_gram52_run32 := by decide +kernel

private theorem box30129_15_gram52_run : box30129_15_gram50_right.bind (run row30129Orientation.signs 53 0x724121707120721072a571957063764260a1a07175417120721070637642605172a5719575a460545042408164515041a465816561546582406261526451a6b864b886b5a6856085658280628652805260325021321042b886b5b2659154215465828652615250424251) = box30129_15_gram52_run32 :=
  run_from_eq row30129Orientation.signs 32 21 0x724121707120721072a571957063764260a1a07175417120721070637642605172a5719575a460545042408164515041a465816561546582406261526451a6b864b886b5a6856085658280628652805260325021321042b886b5b2659154215465828652615250424251 box30129_15_gram52_run0_eq (box30129_15_gram52_run32_eq)

def box30129_15_gram52 : Tree 12 := .close 53 0x724121707120721072a571957063764260a1a07175417120721070637642605172a5719575a460545042408164515041a465816561546582406261526451a6b864b886b5a6856085658280628652805260325021321042b886b5b2659154215465828652615250424251
private theorem box30129_15_gram52_checked : box30129_15_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram52_run (by decide +kernel)

def box30129_15_gram50 : Tree 12 := .split 24 0x64b842b886b5b265658286b5658286b565828652312086b56582865286b5658261baa6b8b2a886b5ba85a685a2858652 4 5 (85959517215219) box30129_15_gram51 box30129_15_gram52
private theorem box30129_15_gram50_checked : box30129_15_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram50_run box30129_15_gram50_left_eq box30129_15_gram50_right_eq box30129_15_gram51_checked box30129_15_gram52_checked

def box30129_15_gram46 : Tree 12 := .split 10 0x615221544251219442b8b2a8b265a68265828652 5 8 (-100068816658213) box30129_15_gram47 box30129_15_gram50
private theorem box30129_15_gram46_checked : box30129_15_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram46_run box30129_15_gram46_left_eq box30129_15_gram46_right_eq box30129_15_gram47_checked box30129_15_gram50_checked

private def box30129_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram45_right.bind (run row30129Orientation.signs 10 0x6152215442513120219442b8b2a8b265a6826582))).map Grid.toRows)
private def box30129_15_gram53_run0 : Option (Grid 12) := box30129_15_gram53_run0Rows.map Grid.ofRows
private theorem box30129_15_gram53_run0_eq : (box30129_15_gram45_right.bind (run row30129Orientation.signs 10 0x6152215442513120219442b8b2a8b265a6826582)) = box30129_15_gram53_run0 := by decide +kernel

private theorem box30129_15_gram53_run : box30129_15_gram45_right.bind (run row30129Orientation.signs 10 0x6152215442513120219442b8b2a8b265a6826582) = box30129_15_gram53_run0 :=
  box30129_15_gram53_run0_eq

private def box30129_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram53_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram53_left : Option (Grid 12) := box30129_15_gram53_leftRows.map Grid.ofRows
private theorem box30129_15_gram53_left_eq : splitChild? row30129Orientation.signs box30129_15_gram53_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram53_left := by decide +kernel

private def box30129_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram53_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram53_right : Option (Grid 12) := box30129_15_gram53_rightRows.map Grid.ofRows
private theorem box30129_15_gram53_right_eq : splitChild? row30129Orientation.signs box30129_15_gram53_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram53_right := by decide +kernel

private def box30129_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram53_left.bind (run row30129Orientation.signs 32 0x607376426042407170417120721064b572a5719575647063658240626052764240816451504142b886b564b572a5b26575647264765465824062615280526052504142b886b564b5b265658240626032321042b886b564b5b265658264513120321086b561b57284215442b861b8b5a8b2a864b581b5b485a285b185))).map Grid.toRows)
private def box30129_15_gram54_run0 : Option (Grid 12) := box30129_15_gram54_run0Rows.map Grid.ofRows
private theorem box30129_15_gram54_run0_eq : (box30129_15_gram53_left.bind (run row30129Orientation.signs 32 0x607376426042407170417120721064b572a5719575647063658240626052764240816451504142b886b564b572a5b26575647264765465824062615280526052504142b886b564b5b265658240626032321042b886b564b5b265658264513120321086b561b57284215442b861b8b5a8b2a864b581b5b485a285b185)) = box30129_15_gram54_run0 := by decide +kernel

private def box30129_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram54_run0.bind (run row30129Orientation.signs 30 0x607376426042407170417120721064b572a5719575647063658240626052764240816451504142b886b564b572a5b265756472647654658240626152))).map Grid.toRows)
private def box30129_15_gram54_run32 : Option (Grid 12) := box30129_15_gram54_run32Rows.map Grid.ofRows
private theorem box30129_15_gram54_run32_eq : (box30129_15_gram54_run0.bind (run row30129Orientation.signs 30 0x607376426042407170417120721064b572a5719575647063658240626052764240816451504142b886b564b572a5b265756472647654658240626152)) = box30129_15_gram54_run32 := by decide +kernel

private theorem box30129_15_gram54_run : box30129_15_gram53_left.bind (run row30129Orientation.signs 62 0x607376426042407170417120721064b572a5719575647063658240626052764240816451504142b886b564b572a5b26575647264765465824062615280526052504142b886b564b5b265658240626032321042b886b564b5b265658264513120321086b561b57284215442b861b8b5a8b2a864b581b5b485a285b185) = box30129_15_gram54_run32 :=
  run_from_eq row30129Orientation.signs 32 30 0x607376426042407170417120721064b572a5719575647063658240626052764240816451504142b886b564b572a5b26575647264765465824062615280526052504142b886b564b5b265658240626032321042b886b564b5b265658264513120321086b561b57284215442b861b8b5a8b2a864b581b5b485a285b185 box30129_15_gram54_run0_eq (box30129_15_gram54_run32_eq)

def box30129_15_gram54 : Tree 12 := .close 62 0x607376426042407170417120721064b572a5719575647063658240626052764240816451504142b886b564b572a5b26575647264765465824062615280526052504142b886b564b5b265658240626032321042b886b564b5b265658264513120321086b561b57284215442b861b8b5a8b2a864b581b5b485a285b185
private theorem box30129_15_gram54_checked : box30129_15_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram54_run (by decide +kernel)

private def box30129_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram53_right.bind (run row30129Orientation.signs 19 0x42b8b265658286b561b56582865286b5658286b5658261bab2a886b5ba85a685a28565828652))).map Grid.toRows)
private def box30129_15_gram55_run0 : Option (Grid 12) := box30129_15_gram55_run0Rows.map Grid.ofRows
private theorem box30129_15_gram55_run0_eq : (box30129_15_gram53_right.bind (run row30129Orientation.signs 19 0x42b8b265658286b561b56582865286b5658286b5658261bab2a886b5ba85a685a28565828652)) = box30129_15_gram55_run0 := by decide +kernel

private theorem box30129_15_gram55_run : box30129_15_gram53_right.bind (run row30129Orientation.signs 19 0x42b8b265658286b561b56582865286b5658286b5658261bab2a886b5ba85a685a28565828652) = box30129_15_gram55_run0 :=
  box30129_15_gram55_run0_eq

private def box30129_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram55_run0 0 0 4 5 (85959517215219) false).map Grid.toRows)
private def box30129_15_gram55_left : Option (Grid 12) := box30129_15_gram55_leftRows.map Grid.ofRows
private theorem box30129_15_gram55_left_eq : splitChild? row30129Orientation.signs box30129_15_gram55_run0 0 0 4 5 (85959517215219) false = box30129_15_gram55_left := by decide +kernel

private def box30129_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram55_run0 0 0 4 5 (85959517215219) true).map Grid.toRows)
private def box30129_15_gram55_right : Option (Grid 12) := box30129_15_gram55_rightRows.map Grid.ofRows
private theorem box30129_15_gram55_right_eq : splitChild? row30129Orientation.signs box30129_15_gram55_run0 0 0 4 5 (85959517215219) true = box30129_15_gram55_right := by decide +kernel

private def box30129_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram55_left.bind (run row30129Orientation.signs 31 0x60737642604260a1a07140717041712072107195a68575a470634062605276426451502164b5a48572a421546582a452615286b572a54285759464514251))).map Grid.toRows)
private def box30129_15_gram56_run0 : Option (Grid 12) := box30129_15_gram56_run0Rows.map Grid.ofRows
private theorem box30129_15_gram56_run0_eq : (box30129_15_gram55_left.bind (run row30129Orientation.signs 31 0x60737642604260a1a07140717041712072107195a68575a470634062605276426451502164b5a48572a421546582a452615286b572a54285759464514251)) = box30129_15_gram56_run0 := by decide +kernel

private theorem box30129_15_gram56_run : box30129_15_gram55_left.bind (run row30129Orientation.signs 31 0x60737642604260a1a07140717041712072107195a68575a470634062605276426451502164b5a48572a421546582a452615286b572a54285759464514251) = box30129_15_gram56_run0 :=
  box30129_15_gram56_run0_eq

def box30129_15_gram56 : Tree 12 := .close 31 0x60737642604260a1a07140717041712072107195a68575a470634062605276426451502164b5a48572a421546582a452615286b572a54285759464514251
private theorem box30129_15_gram56_checked : box30129_15_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram56_run (by decide +kernel)

private def box30129_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram55_right.bind (run row30129Orientation.signs 32 0x50b6b0655074b0546073706374926582406276424071645175417041504171206120721042b8b29460547063406260527642504240815041712042b886b564b5b265b2947264715470636582b062406286528152b0528052605276426451502142b886b564b572a57195b4857594b2949154215465828652615264514251))).map Grid.toRows)
private def box30129_15_gram57_run0 : Option (Grid 12) := box30129_15_gram57_run0Rows.map Grid.ofRows
private theorem box30129_15_gram57_run0_eq : (box30129_15_gram55_right.bind (run row30129Orientation.signs 32 0x50b6b0655074b0546073706374926582406276424071645175417041504171206120721042b8b29460547063406260527642504240815041712042b886b564b5b265b2947264715470636582b062406286528152b0528052605276426451502142b886b564b572a57195b4857594b2949154215465828652615264514251)) = box30129_15_gram57_run0 := by decide +kernel

private def box30129_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram57_run0.bind (run row30129Orientation.signs 31 0x50b6b0655074b0546073706374926582406276424071645175417041504171206120721042b8b29460547063406260527642504240815041712042b886b5))).map Grid.toRows)
private def box30129_15_gram57_run32 : Option (Grid 12) := box30129_15_gram57_run32Rows.map Grid.ofRows
private theorem box30129_15_gram57_run32_eq : (box30129_15_gram57_run0.bind (run row30129Orientation.signs 31 0x50b6b0655074b0546073706374926582406276424071645175417041504171206120721042b8b29460547063406260527642504240815041712042b886b5)) = box30129_15_gram57_run32 := by decide +kernel

private theorem box30129_15_gram57_run : box30129_15_gram55_right.bind (run row30129Orientation.signs 63 0x50b6b0655074b0546073706374926582406276424071645175417041504171206120721042b8b29460547063406260527642504240815041712042b886b564b5b265b2947264715470636582b062406286528152b0528052605276426451502142b886b564b572a57195b4857594b2949154215465828652615264514251) = box30129_15_gram57_run32 :=
  run_from_eq row30129Orientation.signs 32 31 0x50b6b0655074b0546073706374926582406276424071645175417041504171206120721042b8b29460547063406260527642504240815041712042b886b564b5b265b2947264715470636582b062406286528152b0528052605276426451502142b886b564b572a57195b4857594b2949154215465828652615264514251 box30129_15_gram57_run0_eq (box30129_15_gram57_run32_eq)

def box30129_15_gram57 : Tree 12 := .close 63 0x50b6b0655074b0546073706374926582406276424071645175417041504171206120721042b8b29460547063406260527642504240815041712042b886b564b5b265b2947264715470636582b062406286528152b0528052605276426451502142b886b564b572a57195b4857594b2949154215465828652615264514251
private theorem box30129_15_gram57_checked : box30129_15_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram57_run (by decide +kernel)

def box30129_15_gram55 : Tree 12 := .split 19 0x42b8b265658286b561b56582865286b5658286b5658261bab2a886b5ba85a685a28565828652 4 5 (85959517215219) box30129_15_gram56 box30129_15_gram57
private theorem box30129_15_gram55_checked : box30129_15_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram55_run box30129_15_gram55_left_eq box30129_15_gram55_right_eq box30129_15_gram56_checked box30129_15_gram57_checked

def box30129_15_gram53 : Tree 12 := .split 10 0x6152215442513120219442b8b2a8b265a6826582 5 8 (-100068816658213) box30129_15_gram54 box30129_15_gram55
private theorem box30129_15_gram53_checked : box30129_15_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram53_run box30129_15_gram53_left_eq box30129_15_gram53_right_eq box30129_15_gram54_checked box30129_15_gram55_checked

def box30129_15_gram45 : Tree 12 := .split 1 0x9154 2 8 (-159274720698590) box30129_15_gram46 box30129_15_gram53
private theorem box30129_15_gram45_checked : box30129_15_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram45_run box30129_15_gram45_left_eq box30129_15_gram45_right_eq box30129_15_gram46_checked box30129_15_gram53_checked

private def box30129_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram44_right.bind (run row30129Orientation.signs 6 0x81b5b19464b8b48575a49154))).map Grid.toRows)
private def box30129_15_gram58_run0 : Option (Grid 12) := box30129_15_gram58_run0Rows.map Grid.ofRows
private theorem box30129_15_gram58_run0_eq : (box30129_15_gram44_right.bind (run row30129Orientation.signs 6 0x81b5b19464b8b48575a49154)) = box30129_15_gram58_run0 := by decide +kernel

private theorem box30129_15_gram58_run : box30129_15_gram44_right.bind (run row30129Orientation.signs 6 0x81b5b19464b8b48575a49154) = box30129_15_gram58_run0 :=
  box30129_15_gram58_run0_eq

private def box30129_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram58_run0 0 0 2 8 (-159274720698590) false).map Grid.toRows)
private def box30129_15_gram58_left : Option (Grid 12) := box30129_15_gram58_leftRows.map Grid.ofRows
private theorem box30129_15_gram58_left_eq : splitChild? row30129Orientation.signs box30129_15_gram58_run0 0 0 2 8 (-159274720698590) false = box30129_15_gram58_left := by decide +kernel

private def box30129_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram58_run0 0 0 2 8 (-159274720698590) true).map Grid.toRows)
private def box30129_15_gram58_right : Option (Grid 12) := box30129_15_gram58_rightRows.map Grid.ofRows
private theorem box30129_15_gram58_right_eq : splitChild? row30129Orientation.signs box30129_15_gram58_run0 0 0 2 8 (-159274720698590) true = box30129_15_gram58_right := by decide +kernel

private def box30129_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram58_left.bind (run row30129Orientation.signs 7 0x6152219442b8b265658286526582))).map Grid.toRows)
private def box30129_15_gram59_run0 : Option (Grid 12) := box30129_15_gram59_run0Rows.map Grid.ofRows
private theorem box30129_15_gram59_run0_eq : (box30129_15_gram58_left.bind (run row30129Orientation.signs 7 0x6152219442b8b265658286526582)) = box30129_15_gram59_run0 := by decide +kernel

private theorem box30129_15_gram59_run : box30129_15_gram58_left.bind (run row30129Orientation.signs 7 0x6152219442b8b265658286526582) = box30129_15_gram59_run0 :=
  box30129_15_gram59_run0_eq

private def box30129_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram59_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram59_left : Option (Grid 12) := box30129_15_gram59_leftRows.map Grid.ofRows
private theorem box30129_15_gram59_left_eq : splitChild? row30129Orientation.signs box30129_15_gram59_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram59_left := by decide +kernel

private def box30129_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram59_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram59_right : Option (Grid 12) := box30129_15_gram59_rightRows.map Grid.ofRows
private theorem box30129_15_gram59_right_eq : splitChild? row30129Orientation.signs box30129_15_gram59_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram59_right := by decide +kernel

private def box30129_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram59_left.bind (run row30129Orientation.signs 23 0x106260525061502161b881b686b561b521b5b265b594b1946582615261b821b8b2a886b581b5b485b185b5846582))).map Grid.toRows)
private def box30129_15_gram60_run0 : Option (Grid 12) := box30129_15_gram60_run0Rows.map Grid.ofRows
private theorem box30129_15_gram60_run0_eq : (box30129_15_gram59_left.bind (run row30129Orientation.signs 23 0x106260525061502161b881b686b561b521b5b265b594b1946582615261b821b8b2a886b581b5b485b185b5846582)) = box30129_15_gram60_run0 := by decide +kernel

private theorem box30129_15_gram60_run : box30129_15_gram59_left.bind (run row30129Orientation.signs 23 0x106260525061502161b881b686b561b521b5b265b594b1946582615261b821b8b2a886b581b5b485b185b5846582) = box30129_15_gram60_run0 :=
  box30129_15_gram60_run0_eq

def box30129_15_gram60 : Tree 12 := .close 23 0x106260525061502161b881b686b561b521b5b265b594b1946582615261b821b8b2a886b581b5b485b185b5846582
private theorem box30129_15_gram60_checked : box30129_15_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram60_run (by decide +kernel)

private def box30129_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram59_right.bind (run row30129Orientation.signs 17 0x61baa6b865828652615286b521946582865242b886b5a68265828652b2a886b5ba85))).map Grid.toRows)
private def box30129_15_gram61_run0 : Option (Grid 12) := box30129_15_gram61_run0Rows.map Grid.ofRows
private theorem box30129_15_gram61_run0_eq : (box30129_15_gram59_right.bind (run row30129Orientation.signs 17 0x61baa6b865828652615286b521946582865242b886b5a68265828652b2a886b5ba85)) = box30129_15_gram61_run0 := by decide +kernel

private theorem box30129_15_gram61_run : box30129_15_gram59_right.bind (run row30129Orientation.signs 17 0x61baa6b865828652615286b521946582865242b886b5a68265828652b2a886b5ba85) = box30129_15_gram61_run0 :=
  box30129_15_gram61_run0_eq

private def box30129_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram61_run0 0 0 4 5 (106841770670551) false).map Grid.toRows)
private def box30129_15_gram61_left : Option (Grid 12) := box30129_15_gram61_leftRows.map Grid.ofRows
private theorem box30129_15_gram61_left_eq : splitChild? row30129Orientation.signs box30129_15_gram61_run0 0 0 4 5 (106841770670551) false = box30129_15_gram61_left := by decide +kernel

private def box30129_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram61_run0 0 0 4 5 (106841770670551) true).map Grid.toRows)
private def box30129_15_gram61_right : Option (Grid 12) := box30129_15_gram61_rightRows.map Grid.ofRows
private theorem box30129_15_gram61_right_eq : splitChild? row30129Orientation.signs box30129_15_gram61_run0 0 0 4 5 (106841770670551) true = box30129_15_gram61_right := by decide +kernel

private def box30129_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram61_left.bind (run row30129Orientation.signs 15 0x81b6b18686b58165658286b161b886b581b5b165b594b194915486526152))).map Grid.toRows)
private def box30129_15_gram62_run0 : Option (Grid 12) := box30129_15_gram62_run0Rows.map Grid.ofRows
private theorem box30129_15_gram62_run0_eq : (box30129_15_gram61_left.bind (run row30129Orientation.signs 15 0x81b6b18686b58165658286b161b886b581b5b165b594b194915486526152)) = box30129_15_gram62_run0 := by decide +kernel

private theorem box30129_15_gram62_run : box30129_15_gram61_left.bind (run row30129Orientation.signs 15 0x81b6b18686b58165658286b161b886b581b5b165b594b194915486526152) = box30129_15_gram62_run0 :=
  box30129_15_gram62_run0_eq

def box30129_15_gram62 : Tree 12 := .close 15 0x81b6b18686b58165658286b161b886b581b5b165b594b194915486526152
private theorem box30129_15_gram62_checked : box30129_15_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram62_run (by decide +kernel)

private def box30129_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram61_right.bind (run row30129Orientation.signs 7 0x81b686b581b561b5b194b5849154))).map Grid.toRows)
private def box30129_15_gram63_run0 : Option (Grid 12) := box30129_15_gram63_run0Rows.map Grid.ofRows
private theorem box30129_15_gram63_run0_eq : (box30129_15_gram61_right.bind (run row30129Orientation.signs 7 0x81b686b581b561b5b194b5849154)) = box30129_15_gram63_run0 := by decide +kernel

private theorem box30129_15_gram63_run : box30129_15_gram61_right.bind (run row30129Orientation.signs 7 0x81b686b581b561b5b194b5849154) = box30129_15_gram63_run0 :=
  box30129_15_gram63_run0_eq

def box30129_15_gram63 : Tree 12 := .close 7 0x81b686b581b561b5b194b5849154
private theorem box30129_15_gram63_checked : box30129_15_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram63_run (by decide +kernel)

def box30129_15_gram61 : Tree 12 := .split 17 0x61baa6b865828652615286b521946582865242b886b5a68265828652b2a886b5ba85 4 5 (106841770670551) box30129_15_gram62 box30129_15_gram63
private theorem box30129_15_gram61_checked : box30129_15_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram59_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram61_run box30129_15_gram61_left_eq box30129_15_gram61_right_eq box30129_15_gram62_checked box30129_15_gram63_checked

def box30129_15_gram59 : Tree 12 := .split 7 0x6152219442b8b265658286526582 5 8 (-100068816658213) box30129_15_gram60 box30129_15_gram61
private theorem box30129_15_gram59_checked : box30129_15_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram59_run box30129_15_gram59_left_eq box30129_15_gram59_right_eq box30129_15_gram60_checked box30129_15_gram61_checked

private def box30129_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram58_right.bind (run row30129Orientation.signs 26 0xb2942194805250213120321042b8b294219442b861b8b29461423120321042b8b2942194425142b821b8b2a864b5a285b2656582))).map Grid.toRows)
private def box30129_15_gram64_run0 : Option (Grid 12) := box30129_15_gram64_run0Rows.map Grid.ofRows
private theorem box30129_15_gram64_run0_eq : (box30129_15_gram58_right.bind (run row30129Orientation.signs 26 0xb2942194805250213120321042b8b294219442b861b8b29461423120321042b8b2942194425142b821b8b2a864b5a285b2656582)) = box30129_15_gram64_run0 := by decide +kernel

private theorem box30129_15_gram64_run : box30129_15_gram58_right.bind (run row30129Orientation.signs 26 0xb2942194805250213120321042b8b294219442b861b8b29461423120321042b8b2942194425142b821b8b2a864b5a285b2656582) = box30129_15_gram64_run0 :=
  box30129_15_gram64_run0_eq

private def box30129_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram64_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram64_left : Option (Grid 12) := box30129_15_gram64_leftRows.map Grid.ofRows
private theorem box30129_15_gram64_left_eq : splitChild? row30129Orientation.signs box30129_15_gram64_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram64_left := by decide +kernel

private def box30129_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram64_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram64_right : Option (Grid 12) := box30129_15_gram64_rightRows.map Grid.ofRows
private theorem box30129_15_gram64_right_eq : splitChild? row30129Orientation.signs box30129_15_gram64_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram64_right := by decide +kernel

private def box30129_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram64_left.bind (run row30129Orientation.signs 32 0x50745064607370636582406260524052764286b150b164514251612054b842b87598729864b561b560b592a572a5a985b265b06598b4b594b294b194b05460546582b0624062b0526052504250b14081b251759886b564b581b5b485a285b185b5846582b062b05260323210))).map Grid.toRows)
private def box30129_15_gram65_run0 : Option (Grid 12) := box30129_15_gram65_run0Rows.map Grid.ofRows
private theorem box30129_15_gram65_run0_eq : (box30129_15_gram64_left.bind (run row30129Orientation.signs 32 0x50745064607370636582406260524052764286b150b164514251612054b842b87598729864b561b560b592a572a5a985b265b06598b4b594b294b194b05460546582b0624062b0526052504250b14081b251759886b564b581b5b485a285b185b5846582b062b05260323210)) = box30129_15_gram65_run0 := by decide +kernel

private def box30129_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram65_run0.bind (run row30129Orientation.signs 22 0x50745064607370636582406260524052764286b150b164514251612054b842b87598729864b561b560b592a5))).map Grid.toRows)
private def box30129_15_gram65_run32 : Option (Grid 12) := box30129_15_gram65_run32Rows.map Grid.ofRows
private theorem box30129_15_gram65_run32_eq : (box30129_15_gram65_run0.bind (run row30129Orientation.signs 22 0x50745064607370636582406260524052764286b150b164514251612054b842b87598729864b561b560b592a5)) = box30129_15_gram65_run32 := by decide +kernel

private theorem box30129_15_gram65_run : box30129_15_gram64_left.bind (run row30129Orientation.signs 54 0x50745064607370636582406260524052764286b150b164514251612054b842b87598729864b561b560b592a572a5a985b265b06598b4b594b294b194b05460546582b0624062b0526052504250b14081b251759886b564b581b5b485a285b185b5846582b062b05260323210) = box30129_15_gram65_run32 :=
  run_from_eq row30129Orientation.signs 32 22 0x50745064607370636582406260524052764286b150b164514251612054b842b87598729864b561b560b592a572a5a985b265b06598b4b594b294b194b05460546582b0624062b0526052504250b14081b251759886b564b581b5b485a285b185b5846582b062b05260323210 box30129_15_gram65_run0_eq (box30129_15_gram65_run32_eq)

def box30129_15_gram65 : Tree 12 := .close 54 0x50745064607370636582406260524052764286b150b164514251612054b842b87598729864b561b560b592a572a5a985b265b06598b4b594b294b194b05460546582b0624062b0526052504250b14081b251759886b564b581b5b485a285b185b5846582b062b05260323210
private theorem box30129_15_gram65_checked : box30129_15_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram65_run (by decide +kernel)

private def box30129_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram64_right.bind (run row30129Orientation.signs 32 0x542121707120721072a5719570852194706380526052764250b16451758072307120321042b864b5b265b165b054716370636582b0628062406286526152b052805260528742764250b14081645150413120321042b886b564b561b5b265b165b294219472646582b062406286526152b0527642603264515021321042b886b564b5b26571a4b29421946582865261523120321042b886b572a5a485a285))).map Grid.toRows)
private def box30129_15_gram66_run0 : Option (Grid 12) := box30129_15_gram66_run0Rows.map Grid.ofRows
private theorem box30129_15_gram66_run0_eq : (box30129_15_gram64_right.bind (run row30129Orientation.signs 32 0x542121707120721072a5719570852194706380526052764250b16451758072307120321042b864b5b265b165b054716370636582b0628062406286526152b052805260528742764250b14081645150413120321042b886b564b561b5b265b165b294219472646582b062406286526152b0527642603264515021321042b886b564b5b26571a4b29421946582865261523120321042b886b572a5a485a285)) = box30129_15_gram66_run0 := by decide +kernel

private def box30129_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram66_run0.bind (run row30129Orientation.signs 32 0x542121707120721072a5719570852194706380526052764250b16451758072307120321042b864b5b265b165b054716370636582b0628062406286526152b052805260528742764250b14081645150413120321042b886b564b561b5b265))).map Grid.toRows)
private def box30129_15_gram66_run32 : Option (Grid 12) := box30129_15_gram66_run32Rows.map Grid.ofRows
private theorem box30129_15_gram66_run32_eq : (box30129_15_gram66_run0.bind (run row30129Orientation.signs 32 0x542121707120721072a5719570852194706380526052764250b16451758072307120321042b864b5b265b165b054716370636582b0628062406286526152b052805260528742764250b14081645150413120321042b886b564b561b5b265)) = box30129_15_gram66_run32 := by decide +kernel

private def box30129_15_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram66_run32.bind (run row30129Orientation.signs 15 0x542121707120721072a5719570852194706380526052764250b164517580))).map Grid.toRows)
private def box30129_15_gram66_run64 : Option (Grid 12) := box30129_15_gram66_run64Rows.map Grid.ofRows
private theorem box30129_15_gram66_run64_eq : (box30129_15_gram66_run32.bind (run row30129Orientation.signs 15 0x542121707120721072a5719570852194706380526052764250b164517580)) = box30129_15_gram66_run64 := by decide +kernel

private theorem box30129_15_gram66_run : box30129_15_gram64_right.bind (run row30129Orientation.signs 79 0x542121707120721072a5719570852194706380526052764250b16451758072307120321042b864b5b265b165b054716370636582b0628062406286526152b052805260528742764250b14081645150413120321042b886b564b561b5b265b165b294219472646582b062406286526152b0527642603264515021321042b886b564b5b26571a4b29421946582865261523120321042b886b572a5a485a285) = box30129_15_gram66_run64 :=
  run_from_eq row30129Orientation.signs 32 47 0x542121707120721072a5719570852194706380526052764250b16451758072307120321042b864b5b265b165b054716370636582b0628062406286526152b052805260528742764250b14081645150413120321042b886b564b561b5b265b165b294219472646582b062406286526152b0527642603264515021321042b886b564b5b26571a4b29421946582865261523120321042b886b572a5a485a285 box30129_15_gram66_run0_eq (run_from_eq row30129Orientation.signs 32 15 0x542121707120721072a5719570852194706380526052764250b16451758072307120321042b864b5b265b165b054716370636582b0628062406286526152b052805260528742764250b14081645150413120321042b886b564b561b5b265 box30129_15_gram66_run32_eq (box30129_15_gram66_run64_eq))

def box30129_15_gram66 : Tree 12 := .close 79 0x542121707120721072a5719570852194706380526052764250b16451758072307120321042b864b5b265b165b054716370636582b0628062406286526152b052805260528742764250b14081645150413120321042b886b564b561b5b265b165b294219472646582b062406286526152b0527642603264515021321042b886b564b5b26571a4b29421946582865261523120321042b886b572a5a485a285
private theorem box30129_15_gram66_checked : box30129_15_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram66_run (by decide +kernel)

def box30129_15_gram64 : Tree 12 := .split 26 0xb2942194805250213120321042b8b294219442b861b8b29461423120321042b8b2942194425142b821b8b2a864b5a285b2656582 5 8 (-100068816658213) box30129_15_gram65 box30129_15_gram66
private theorem box30129_15_gram64_checked : box30129_15_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram64_run box30129_15_gram64_left_eq box30129_15_gram64_right_eq box30129_15_gram65_checked box30129_15_gram66_checked

def box30129_15_gram58 : Tree 12 := .split 6 0x81b5b19464b8b48575a49154 2 8 (-159274720698590) box30129_15_gram59 box30129_15_gram64
private theorem box30129_15_gram58_checked : box30129_15_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram58_run box30129_15_gram58_left_eq box30129_15_gram58_right_eq box30129_15_gram59_checked box30129_15_gram64_checked

def box30129_15_gram44 : Tree 12 := .split 3 0xa285b1858652 4 5 (96400643942885) box30129_15_gram45 box30129_15_gram58
theorem box30129_15_gram44_checked : box30129_15_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram44_run box30129_15_gram44_left_eq box30129_15_gram44_right_eq box30129_15_gram45_checked box30129_15_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
