module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

/-! # Gram checks for row 30129 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_5_gram46_run : box30129_5_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram2_right

private def box30129_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram2_right 0 0 5 8 (-81660115695471) false).map Grid.toRows)
private def box30129_5_gram46_left : Option (Grid 12) := box30129_5_gram46_leftRows.map Grid.ofRows
private theorem box30129_5_gram46_left_eq : splitChild? row30129Orientation.signs box30129_5_gram2_right 0 0 5 8 (-81660115695471) false = box30129_5_gram46_left := by decide +kernel

private def box30129_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram2_right 0 0 5 8 (-81660115695471) true).map Grid.toRows)
private def box30129_5_gram46_right : Option (Grid 12) := box30129_5_gram46_rightRows.map Grid.ofRows
private theorem box30129_5_gram46_right_eq : splitChild? row30129Orientation.signs box30129_5_gram2_right 0 0 5 8 (-81660115695471) true = box30129_5_gram46_right := by decide +kernel

private def box30129_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram46_left.bind (run row30129Orientation.signs 10 0x42b8b2a5a28585baba8585ba86b5ba85b4859852))).map Grid.toRows)
private def box30129_5_gram47_run0 : Option (Grid 12) := box30129_5_gram47_run0Rows.map Grid.ofRows
private theorem box30129_5_gram47_run0_eq : (box30129_5_gram46_left.bind (run row30129Orientation.signs 10 0x42b8b2a5a28585baba8585ba86b5ba85b4859852)) = box30129_5_gram47_run0 := by decide +kernel

private theorem box30129_5_gram47_run : box30129_5_gram46_left.bind (run row30129Orientation.signs 10 0x42b8b2a5a28585baba8585ba86b5ba85b4859852) = box30129_5_gram47_run0 :=
  box30129_5_gram47_run0_eq

private def box30129_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram47_run0 0 0 4 5 (69132184190016) false).map Grid.toRows)
private def box30129_5_gram47_left : Option (Grid 12) := box30129_5_gram47_leftRows.map Grid.ofRows
private theorem box30129_5_gram47_left_eq : splitChild? row30129Orientation.signs box30129_5_gram47_run0 0 0 4 5 (69132184190016) false = box30129_5_gram47_left := by decide +kernel

private def box30129_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram47_run0 0 0 4 5 (69132184190016) true).map Grid.toRows)
private def box30129_5_gram47_right : Option (Grid 12) := box30129_5_gram47_rightRows.map Grid.ofRows
private theorem box30129_5_gram47_right_eq : splitChild? row30129Orientation.signs box30129_5_gram47_run0 0 0 4 5 (69132184190016) true = box30129_5_gram47_right := by decide +kernel

private def box30129_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram47_left.bind (run row30129Orientation.signs 6 0x9854549142b8b49542959154))).map Grid.toRows)
private def box30129_5_gram48_run0 : Option (Grid 12) := box30129_5_gram48_run0Rows.map Grid.ofRows
private theorem box30129_5_gram48_run0_eq : (box30129_5_gram47_left.bind (run row30129Orientation.signs 6 0x9854549142b8b49542959154)) = box30129_5_gram48_run0 := by decide +kernel

private theorem box30129_5_gram48_run : box30129_5_gram47_left.bind (run row30129Orientation.signs 6 0x9854549142b8b49542959154) = box30129_5_gram48_run0 :=
  box30129_5_gram48_run0_eq

private def box30129_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram48_run0 0 0 2 8 (-93160502090558) false).map Grid.toRows)
private def box30129_5_gram48_left : Option (Grid 12) := box30129_5_gram48_leftRows.map Grid.ofRows
private theorem box30129_5_gram48_left_eq : splitChild? row30129Orientation.signs box30129_5_gram48_run0 0 0 2 8 (-93160502090558) false = box30129_5_gram48_left := by decide +kernel

private def box30129_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram48_run0 0 0 2 8 (-93160502090558) true).map Grid.toRows)
private def box30129_5_gram48_right : Option (Grid 12) := box30129_5_gram48_rightRows.map Grid.ofRows
private theorem box30129_5_gram48_right_eq : splitChild? row30129Orientation.signs box30129_5_gram48_run0 0 0 2 8 (-93160502090558) true = box30129_5_gram48_right := by decide +kernel

private def box30129_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram48_left.bind (run row30129Orientation.signs 32 0x42a8a4b5ba54a254a482b562ba4242b8b498a4b5ba85b265b284a254a482b5629842654285ba42b8b49864b5a2b5b2a5ba85b284a254925465b2a482b56298425491a4b864b842b8b498a2b5b284b2549154984242b8b4989842))).map Grid.toRows)
private def box30129_5_gram49_run0 : Option (Grid 12) := box30129_5_gram49_run0Rows.map Grid.ofRows
private theorem box30129_5_gram49_run0_eq : (box30129_5_gram48_left.bind (run row30129Orientation.signs 32 0x42a8a4b5ba54a254a482b562ba4242b8b498a4b5ba85b265b284a254a482b5629842654285ba42b8b49864b5a2b5b2a5ba85b284a254925465b2a482b56298425491a4b864b842b8b498a2b5b284b2549154984242b8b4989842)) = box30129_5_gram49_run0 := by decide +kernel

private def box30129_5_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram49_run0.bind (run row30129Orientation.signs 13 0x42a8a4b5ba54a254a482b562ba4242b8b498a4b5ba85b265b284))).map Grid.toRows)
private def box30129_5_gram49_run32 : Option (Grid 12) := box30129_5_gram49_run32Rows.map Grid.ofRows
private theorem box30129_5_gram49_run32_eq : (box30129_5_gram49_run0.bind (run row30129Orientation.signs 13 0x42a8a4b5ba54a254a482b562ba4242b8b498a4b5ba85b265b284)) = box30129_5_gram49_run32 := by decide +kernel

private theorem box30129_5_gram49_run : box30129_5_gram48_left.bind (run row30129Orientation.signs 45 0x42a8a4b5ba54a254a482b562ba4242b8b498a4b5ba85b265b284a254a482b5629842654285ba42b8b49864b5a2b5b2a5ba85b284a254925465b2a482b56298425491a4b864b842b8b498a2b5b284b2549154984242b8b4989842) = box30129_5_gram49_run32 :=
  run_from_eq row30129Orientation.signs 32 13 0x42a8a4b5ba54a254a482b562ba4242b8b498a4b5ba85b265b284a254a482b5629842654285ba42b8b49864b5a2b5b2a5ba85b284a254925465b2a482b56298425491a4b864b842b8b498a2b5b284b2549154984242b8b4989842 box30129_5_gram49_run0_eq (box30129_5_gram49_run32_eq)

def box30129_5_gram49 : Tree 12 := .close 45 0x42a8a4b5ba54a254a482b562ba4242b8b498a4b5ba85b265b284a254a482b5629842654285ba42b8b49864b5a2b5b2a5ba85b284a254925465b2a482b56298425491a4b864b842b8b498a2b5b284b2549154984242b8b4989842
private theorem box30129_5_gram49_checked : box30129_5_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram48_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram49_run (by decide +kernel)

private def box30129_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram48_right.bind (run row30129Orientation.signs 8 0xb852854242b882b5b2a5a285b284b254))).map Grid.toRows)
private def box30129_5_gram50_run0 : Option (Grid 12) := box30129_5_gram50_run0Rows.map Grid.ofRows
private theorem box30129_5_gram50_run0_eq : (box30129_5_gram48_right.bind (run row30129Orientation.signs 8 0xb852854242b882b5b2a5a285b284b254)) = box30129_5_gram50_run0 := by decide +kernel

private theorem box30129_5_gram50_run : box30129_5_gram48_right.bind (run row30129Orientation.signs 8 0xb852854242b882b5b2a5a285b284b254) = box30129_5_gram50_run0 :=
  box30129_5_gram50_run0_eq

def box30129_5_gram50 : Tree 12 := .close 8 0xb852854242b882b5b2a5a285b284b254
private theorem box30129_5_gram50_checked : box30129_5_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram48_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram50_run (by decide +kernel)

def box30129_5_gram48 : Tree 12 := .split 6 0x9854549142b8b49542959154 2 8 (-93160502090558) box30129_5_gram49 box30129_5_gram50
private theorem box30129_5_gram48_checked : box30129_5_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram47_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram48_run box30129_5_gram48_left_eq box30129_5_gram48_right_eq box30129_5_gram49_checked box30129_5_gram50_checked

private def box30129_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram47_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485759421949154))).map Grid.toRows)
private def box30129_5_gram51_run0 : Option (Grid 12) := box30129_5_gram51_run0Rows.map Grid.ofRows
private theorem box30129_5_gram51_run0_eq : (box30129_5_gram47_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485759421949154)) = box30129_5_gram51_run0 := by decide +kernel

private theorem box30129_5_gram51_run : box30129_5_gram47_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485759421949154) = box30129_5_gram51_run0 :=
  box30129_5_gram51_run0_eq

private def box30129_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram51_run0 0 0 2 8 (-93160502090558) false).map Grid.toRows)
private def box30129_5_gram51_left : Option (Grid 12) := box30129_5_gram51_leftRows.map Grid.ofRows
private theorem box30129_5_gram51_left_eq : splitChild? row30129Orientation.signs box30129_5_gram51_run0 0 0 2 8 (-93160502090558) false = box30129_5_gram51_left := by decide +kernel

private def box30129_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram51_run0 0 0 2 8 (-93160502090558) true).map Grid.toRows)
private def box30129_5_gram51_right : Option (Grid 12) := box30129_5_gram51_rightRows.map Grid.ofRows
private theorem box30129_5_gram51_right_eq : splitChild? row30129Orientation.signs box30129_5_gram51_run0 0 0 2 8 (-93160502090558) true = box30129_5_gram51_right := by decide +kernel

private def box30129_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram51_left.bind (run row30129Orientation.signs 7 0xb498b294984242513120219442b8))).map Grid.toRows)
private def box30129_5_gram52_run0 : Option (Grid 12) := box30129_5_gram52_run0Rows.map Grid.ofRows
private theorem box30129_5_gram52_run0_eq : (box30129_5_gram51_left.bind (run row30129Orientation.signs 7 0xb498b294984242513120219442b8)) = box30129_5_gram52_run0 := by decide +kernel

private theorem box30129_5_gram52_run : box30129_5_gram51_left.bind (run row30129Orientation.signs 7 0xb498b294984242513120219442b8) = box30129_5_gram52_run0 :=
  box30129_5_gram52_run0_eq

private def box30129_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram52_run0 0 0 5 8 (-110639392171849) false).map Grid.toRows)
private def box30129_5_gram52_left : Option (Grid 12) := box30129_5_gram52_leftRows.map Grid.ofRows
private theorem box30129_5_gram52_left_eq : splitChild? row30129Orientation.signs box30129_5_gram52_run0 0 0 5 8 (-110639392171849) false = box30129_5_gram52_left := by decide +kernel

private def box30129_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram52_run0 0 0 5 8 (-110639392171849) true).map Grid.toRows)
private def box30129_5_gram52_right : Option (Grid 12) := box30129_5_gram52_rightRows.map Grid.ofRows
private theorem box30129_5_gram52_right_eq : splitChild? row30129Orientation.signs box30129_5_gram52_run0 0 0 5 8 (-110639392171849) true = box30129_5_gram52_right := by decide +kernel

private def box30129_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram52_left.bind (run row30129Orientation.signs 32 0x509770955074756490737063406290524052764265b150b154617230612093a764b561b560b57063b1a2b062b052605276426542504250b1a361645164b5a1b561b5ba85b265b2847654b1a26582b0624062a9526152a6426542603272303120321085ba61ba64b842b8a6b564b5a1b5b2a5ba85a28572a486b265b2b1a261a2a48250213120321085baa6b5a2b5b2a5ba85a285b1942194b284725485baa4b864b842b8b5a886b5b2a572a5ba85b485a285))).map Grid.toRows)
private def box30129_5_gram53_run0 : Option (Grid 12) := box30129_5_gram53_run0Rows.map Grid.ofRows
private theorem box30129_5_gram53_run0_eq : (box30129_5_gram52_left.bind (run row30129Orientation.signs 32 0x509770955074756490737063406290524052764265b150b154617230612093a764b561b560b57063b1a2b062b052605276426542504250b1a361645164b5a1b561b5ba85b265b2847654b1a26582b0624062a9526152a6426542603272303120321085ba61ba64b842b8a6b564b5a1b5b2a5ba85a28572a486b265b2b1a261a2a48250213120321085baa6b5a2b5b2a5ba85a285b1942194b284725485baa4b864b842b8b5a886b5b2a572a5ba85b485a285)) = box30129_5_gram53_run0 := by decide +kernel

private def box30129_5_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram53_run0.bind (run row30129Orientation.signs 32 0x509770955074756490737063406290524052764265b150b154617230612093a764b561b560b57063b1a2b062b052605276426542504250b1a361645164b5a1b561b5ba85b265b2847654b1a26582b0624062a9526152a6426542603272303120321085ba61ba64b842b8a6b564b5a1b5b2a5))).map Grid.toRows)
private def box30129_5_gram53_run32 : Option (Grid 12) := box30129_5_gram53_run32Rows.map Grid.ofRows
private theorem box30129_5_gram53_run32_eq : (box30129_5_gram53_run0.bind (run row30129Orientation.signs 32 0x509770955074756490737063406290524052764265b150b154617230612093a764b561b560b57063b1a2b062b052605276426542504250b1a361645164b5a1b561b5ba85b265b2847654b1a26582b0624062a9526152a6426542603272303120321085ba61ba64b842b8a6b564b5a1b5b2a5)) = box30129_5_gram53_run32 := by decide +kernel

private def box30129_5_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram53_run32.bind (run row30129Orientation.signs 25 0x509770955074756490737063406290524052764265b150b154617230612093a764b561b560b57063b1a2b062b05260527642))).map Grid.toRows)
private def box30129_5_gram53_run64 : Option (Grid 12) := box30129_5_gram53_run64Rows.map Grid.ofRows
private theorem box30129_5_gram53_run64_eq : (box30129_5_gram53_run32.bind (run row30129Orientation.signs 25 0x509770955074756490737063406290524052764265b150b154617230612093a764b561b560b57063b1a2b062b05260527642)) = box30129_5_gram53_run64 := by decide +kernel

private theorem box30129_5_gram53_run : box30129_5_gram52_left.bind (run row30129Orientation.signs 89 0x509770955074756490737063406290524052764265b150b154617230612093a764b561b560b57063b1a2b062b052605276426542504250b1a361645164b5a1b561b5ba85b265b2847654b1a26582b0624062a9526152a6426542603272303120321085ba61ba64b842b8a6b564b5a1b5b2a5ba85a28572a486b265b2b1a261a2a48250213120321085baa6b5a2b5b2a5ba85a285b1942194b284725485baa4b864b842b8b5a886b5b2a572a5ba85b485a285) = box30129_5_gram53_run64 :=
  run_from_eq row30129Orientation.signs 32 57 0x509770955074756490737063406290524052764265b150b154617230612093a764b561b560b57063b1a2b062b052605276426542504250b1a361645164b5a1b561b5ba85b265b2847654b1a26582b0624062a9526152a6426542603272303120321085ba61ba64b842b8a6b564b5a1b5b2a5ba85a28572a486b265b2b1a261a2a48250213120321085baa6b5a2b5b2a5ba85a285b1942194b284725485baa4b864b842b8b5a886b5b2a572a5ba85b485a285 box30129_5_gram53_run0_eq (run_from_eq row30129Orientation.signs 32 25 0x509770955074756490737063406290524052764265b150b154617230612093a764b561b560b57063b1a2b062b052605276426542504250b1a361645164b5a1b561b5ba85b265b2847654b1a26582b0624062a9526152a6426542603272303120321085ba61ba64b842b8a6b564b5a1b5b2a5 box30129_5_gram53_run32_eq (box30129_5_gram53_run64_eq))

def box30129_5_gram53 : Tree 12 := .close 89 0x509770955074756490737063406290524052764265b150b154617230612093a764b561b560b57063b1a2b062b052605276426542504250b1a361645164b5a1b561b5ba85b265b2847654b1a26582b0624062a9526152a6426542603272303120321085ba61ba64b842b8a6b564b5a1b5b2a5ba85a28572a486b265b2b1a261a2a48250213120321085baa6b5a2b5b2a5ba85a285b1942194b284725485baa4b864b842b8b5a886b5b2a572a5ba85b485a285
private theorem box30129_5_gram53_checked : box30129_5_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram53_run (by decide +kernel)

private def box30129_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram52_right.bind (run row30129Orientation.signs 32 0x42b864b560b570636582b062b052605240527642504250b164507230312064b860b5b2657254706386b26582b482b0624062b05260524052504250b164b842b864b5b265b194b284765486b2b1a26582b482b0624062b052605250b164b842b8b265b194b28486b2b1a26582b482b062b05260325021321042b864b5b265b1942194b28486b265823120321064b842b8b265219486b26582b28486b242b8b2656582b28486b242b8b284b498b294984242b8b2a572a5ba85a285))).map Grid.toRows)
private def box30129_5_gram54_run0 : Option (Grid 12) := box30129_5_gram54_run0Rows.map Grid.ofRows
private theorem box30129_5_gram54_run0_eq : (box30129_5_gram52_right.bind (run row30129Orientation.signs 32 0x42b864b560b570636582b062b052605240527642504250b164507230312064b860b5b2657254706386b26582b482b0624062b05260524052504250b164b842b864b5b265b194b284765486b2b1a26582b482b0624062b052605250b164b842b8b265b194b28486b2b1a26582b482b062b05260325021321042b864b5b265b1942194b28486b265823120321064b842b8b265219486b26582b28486b242b8b2656582b28486b242b8b284b498b294984242b8b2a572a5ba85a285)) = box30129_5_gram54_run0 := by decide +kernel

private def box30129_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram54_run0.bind (run row30129Orientation.signs 32 0x42b864b560b570636582b062b052605240527642504250b164507230312064b860b5b2657254706386b26582b482b0624062b05260524052504250b164b842b864b5b265b194b284765486b2b1a26582b482b0624062b052605250b164b842b8b265b194b28486b2b1a26582b482b062b05260325021321042b8))).map Grid.toRows)
private def box30129_5_gram54_run32 : Option (Grid 12) := box30129_5_gram54_run32Rows.map Grid.ofRows
private theorem box30129_5_gram54_run32_eq : (box30129_5_gram54_run0.bind (run row30129Orientation.signs 32 0x42b864b560b570636582b062b052605240527642504250b164507230312064b860b5b2657254706386b26582b482b0624062b05260524052504250b164b842b864b5b265b194b284765486b2b1a26582b482b0624062b052605250b164b842b8b265b194b28486b2b1a26582b482b062b05260325021321042b8)) = box30129_5_gram54_run32 := by decide +kernel

private def box30129_5_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram54_run32.bind (run row30129Orientation.signs 29 0x42b864b560b570636582b062b052605240527642504250b164507230312064b860b5b2657254706386b26582b482b0624062b052605240525042))).map Grid.toRows)
private def box30129_5_gram54_run64 : Option (Grid 12) := box30129_5_gram54_run64Rows.map Grid.ofRows
private theorem box30129_5_gram54_run64_eq : (box30129_5_gram54_run32.bind (run row30129Orientation.signs 29 0x42b864b560b570636582b062b052605240527642504250b164507230312064b860b5b2657254706386b26582b482b0624062b052605240525042)) = box30129_5_gram54_run64 := by decide +kernel

private theorem box30129_5_gram54_run : box30129_5_gram52_right.bind (run row30129Orientation.signs 93 0x42b864b560b570636582b062b052605240527642504250b164507230312064b860b5b2657254706386b26582b482b0624062b05260524052504250b164b842b864b5b265b194b284765486b2b1a26582b482b0624062b052605250b164b842b8b265b194b28486b2b1a26582b482b062b05260325021321042b864b5b265b1942194b28486b265823120321064b842b8b265219486b26582b28486b242b8b2656582b28486b242b8b284b498b294984242b8b2a572a5ba85a285) = box30129_5_gram54_run64 :=
  run_from_eq row30129Orientation.signs 32 61 0x42b864b560b570636582b062b052605240527642504250b164507230312064b860b5b2657254706386b26582b482b0624062b05260524052504250b164b842b864b5b265b194b284765486b2b1a26582b482b0624062b052605250b164b842b8b265b194b28486b2b1a26582b482b062b05260325021321042b864b5b265b1942194b28486b265823120321064b842b8b265219486b26582b28486b242b8b2656582b28486b242b8b284b498b294984242b8b2a572a5ba85a285 box30129_5_gram54_run0_eq (run_from_eq row30129Orientation.signs 32 29 0x42b864b560b570636582b062b052605240527642504250b164507230312064b860b5b2657254706386b26582b482b0624062b05260524052504250b164b842b864b5b265b194b284765486b2b1a26582b482b0624062b052605250b164b842b8b265b194b28486b2b1a26582b482b062b05260325021321042b8 box30129_5_gram54_run32_eq (box30129_5_gram54_run64_eq))

private def box30129_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram54_run64 0 0 4 5 (91944236588365) false).map Grid.toRows)
private def box30129_5_gram54_left : Option (Grid 12) := box30129_5_gram54_leftRows.map Grid.ofRows
private theorem box30129_5_gram54_left_eq : splitChild? row30129Orientation.signs box30129_5_gram54_run64 0 0 4 5 (91944236588365) false = box30129_5_gram54_left := by decide +kernel

private def box30129_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram54_run64 0 0 4 5 (91944236588365) true).map Grid.toRows)
private def box30129_5_gram54_right : Option (Grid 12) := box30129_5_gram54_rightRows.map Grid.ofRows
private theorem box30129_5_gram54_right_eq : splitChild? row30129Orientation.signs box30129_5_gram54_run64 0 0 4 5 (91944236588365) true = box30129_5_gram54_right := by decide +kernel

private def box30129_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram54_left.bind (run row30129Orientation.signs 19 0x7450752074107210719550747254915470547063406240527642754250b14251645072303210))).map Grid.toRows)
private def box30129_5_gram55_run0 : Option (Grid 12) := box30129_5_gram55_run0Rows.map Grid.ofRows
private theorem box30129_5_gram55_run0_eq : (box30129_5_gram54_left.bind (run row30129Orientation.signs 19 0x7450752074107210719550747254915470547063406240527642754250b14251645072303210)) = box30129_5_gram55_run0 := by decide +kernel

private theorem box30129_5_gram55_run : box30129_5_gram54_left.bind (run row30129Orientation.signs 19 0x7450752074107210719550747254915470547063406240527642754250b14251645072303210) = box30129_5_gram55_run0 :=
  box30129_5_gram55_run0_eq

def box30129_5_gram55 : Tree 12 := .close 19 0x7450752074107210719550747254915470547063406240527642754250b14251645072303210
private theorem box30129_5_gram55_checked : box30129_5_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram55_run (by decide +kernel)

private def box30129_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram54_right.bind (run row30129Orientation.signs 9 0x705470634062405276424251504164507230))).map Grid.toRows)
private def box30129_5_gram56_run0 : Option (Grid 12) := box30129_5_gram56_run0Rows.map Grid.ofRows
private theorem box30129_5_gram56_run0_eq : (box30129_5_gram54_right.bind (run row30129Orientation.signs 9 0x705470634062405276424251504164507230)) = box30129_5_gram56_run0 := by decide +kernel

private theorem box30129_5_gram56_run : box30129_5_gram54_right.bind (run row30129Orientation.signs 9 0x705470634062405276424251504164507230) = box30129_5_gram56_run0 :=
  box30129_5_gram56_run0_eq

def box30129_5_gram56 : Tree 12 := .close 9 0x705470634062405276424251504164507230
private theorem box30129_5_gram56_checked : box30129_5_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram56_run (by decide +kernel)

def box30129_5_gram54 : Tree 12 := .split 93 0x42b864b560b570636582b062b052605240527642504250b164507230312064b860b5b2657254706386b26582b482b0624062b05260524052504250b164b842b864b5b265b194b284765486b2b1a26582b482b0624062b052605250b164b842b8b265b194b28486b2b1a26582b482b062b05260325021321042b864b5b265b1942194b28486b265823120321064b842b8b265219486b26582b28486b242b8b2656582b28486b242b8b284b498b294984242b8b2a572a5ba85a285 4 5 (91944236588365) box30129_5_gram55 box30129_5_gram56
private theorem box30129_5_gram54_checked : box30129_5_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram52_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram54_run box30129_5_gram54_left_eq box30129_5_gram54_right_eq box30129_5_gram55_checked box30129_5_gram56_checked

def box30129_5_gram52 : Tree 12 := .split 7 0xb498b294984242513120219442b8 5 8 (-110639392171849) box30129_5_gram53 box30129_5_gram54
private theorem box30129_5_gram52_checked : box30129_5_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram52_run box30129_5_gram52_left_eq box30129_5_gram52_right_eq box30129_5_gram53_checked box30129_5_gram54_checked

private def box30129_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram51_right.bind (run row30129Orientation.signs 22 0xb984984292b842b8b49882b5b2a5a28598b4b28485b29842425142b8b49882b52194b284984242b8b2a5a285))).map Grid.toRows)
private def box30129_5_gram57_run0 : Option (Grid 12) := box30129_5_gram57_run0Rows.map Grid.ofRows
private theorem box30129_5_gram57_run0_eq : (box30129_5_gram51_right.bind (run row30129Orientation.signs 22 0xb984984292b842b8b49882b5b2a5a28598b4b28485b29842425142b8b49882b52194b284984242b8b2a5a285)) = box30129_5_gram57_run0 := by decide +kernel

private theorem box30129_5_gram57_run : box30129_5_gram51_right.bind (run row30129Orientation.signs 22 0xb984984292b842b8b49882b5b2a5a28598b4b28485b29842425142b8b49882b52194b284984242b8b2a5a285) = box30129_5_gram57_run0 :=
  box30129_5_gram57_run0_eq

def box30129_5_gram57 : Tree 12 := .close 22 0xb984984292b842b8b49882b5b2a5a28598b4b28485b29842425142b8b49882b52194b284984242b8b2a5a285
private theorem box30129_5_gram57_checked : box30129_5_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram57_run (by decide +kernel)

def box30129_5_gram51 : Tree 12 := .split 8 0x42512194425142b8b485759421949154 2 8 (-93160502090558) box30129_5_gram52 box30129_5_gram57
private theorem box30129_5_gram51_checked : box30129_5_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram47_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram51_run box30129_5_gram51_left_eq box30129_5_gram51_right_eq box30129_5_gram52_checked box30129_5_gram57_checked

def box30129_5_gram47 : Tree 12 := .split 10 0x42b8b2a5a28585baba8585ba86b5ba85b4859852 4 5 (69132184190016) box30129_5_gram48 box30129_5_gram51
private theorem box30129_5_gram47_checked : box30129_5_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram46_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram47_run box30129_5_gram47_left_eq box30129_5_gram47_right_eq box30129_5_gram48_checked box30129_5_gram51_checked

private theorem box30129_5_gram58_run : box30129_5_gram46_right.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram46_right :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram46_right

private def box30129_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram46_right 0 0 4 5 (69132184190016) false).map Grid.toRows)
private def box30129_5_gram58_left : Option (Grid 12) := box30129_5_gram58_leftRows.map Grid.ofRows
private theorem box30129_5_gram58_left_eq : splitChild? row30129Orientation.signs box30129_5_gram46_right 0 0 4 5 (69132184190016) false = box30129_5_gram58_left := by decide +kernel

private def box30129_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram46_right 0 0 4 5 (69132184190016) true).map Grid.toRows)
private def box30129_5_gram58_right : Option (Grid 12) := box30129_5_gram58_rightRows.map Grid.ofRows
private theorem box30129_5_gram58_right_eq : splitChild? row30129Orientation.signs box30129_5_gram46_right 0 0 4 5 (69132184190016) true = box30129_5_gram58_right := by decide +kernel

private def box30129_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram58_left.bind (run row30129Orientation.signs 11 0x74b5748587b475b4b784b754875454b9b495b4857594))).map Grid.toRows)
private def box30129_5_gram59_run0 : Option (Grid 12) := box30129_5_gram59_run0Rows.map Grid.ofRows
private theorem box30129_5_gram59_run0_eq : (box30129_5_gram58_left.bind (run row30129Orientation.signs 11 0x74b5748587b475b4b784b754875454b9b495b4857594)) = box30129_5_gram59_run0 := by decide +kernel

private theorem box30129_5_gram59_run : box30129_5_gram58_left.bind (run row30129Orientation.signs 11 0x74b5748587b475b4b784b754875454b9b495b4857594) = box30129_5_gram59_run0 :=
  box30129_5_gram59_run0_eq

def box30129_5_gram59 : Tree 12 := .close 11 0x74b5748587b475b4b784b754875454b9b495b4857594
private theorem box30129_5_gram59_checked : box30129_5_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram58_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram59_run (by decide +kernel)

private def box30129_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram58_right.bind (run row30129Orientation.signs 3 0xb49575949154))).map Grid.toRows)
private def box30129_5_gram60_run0 : Option (Grid 12) := box30129_5_gram60_run0Rows.map Grid.ofRows
private theorem box30129_5_gram60_run0_eq : (box30129_5_gram58_right.bind (run row30129Orientation.signs 3 0xb49575949154)) = box30129_5_gram60_run0 := by decide +kernel

private theorem box30129_5_gram60_run : box30129_5_gram58_right.bind (run row30129Orientation.signs 3 0xb49575949154) = box30129_5_gram60_run0 :=
  box30129_5_gram60_run0_eq

private def box30129_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram60_run0 0 0 2 8 (-93160502090558) false).map Grid.toRows)
private def box30129_5_gram60_left : Option (Grid 12) := box30129_5_gram60_leftRows.map Grid.ofRows
private theorem box30129_5_gram60_left_eq : splitChild? row30129Orientation.signs box30129_5_gram60_run0 0 0 2 8 (-93160502090558) false = box30129_5_gram60_left := by decide +kernel

private def box30129_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram60_run0 0 0 2 8 (-93160502090558) true).map Grid.toRows)
private def box30129_5_gram60_right : Option (Grid 12) := box30129_5_gram60_rightRows.map Grid.ofRows
private theorem box30129_5_gram60_right_eq : splitChild? row30129Orientation.signs box30129_5_gram60_run0 0 0 2 8 (-93160502090558) true = box30129_5_gram60_right := by decide +kernel

private def box30129_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram60_left.bind (run row30129Orientation.signs 19 0x6582425164b886b581a421946582425142b886b5b2652194658242b886b5b285b26565828652))).map Grid.toRows)
private def box30129_5_gram61_run0 : Option (Grid 12) := box30129_5_gram61_run0Rows.map Grid.ofRows
private theorem box30129_5_gram61_run0_eq : (box30129_5_gram60_left.bind (run row30129Orientation.signs 19 0x6582425164b886b581a421946582425142b886b5b2652194658242b886b5b285b26565828652)) = box30129_5_gram61_run0 := by decide +kernel

private theorem box30129_5_gram61_run : box30129_5_gram60_left.bind (run row30129Orientation.signs 19 0x6582425164b886b581a421946582425142b886b5b2652194658242b886b5b285b26565828652) = box30129_5_gram61_run0 :=
  box30129_5_gram61_run0_eq

private def box30129_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram61_run0 0 0 5 8 (-50321834966579) false).map Grid.toRows)
private def box30129_5_gram61_left : Option (Grid 12) := box30129_5_gram61_leftRows.map Grid.ofRows
private theorem box30129_5_gram61_left_eq : splitChild? row30129Orientation.signs box30129_5_gram61_run0 0 0 5 8 (-50321834966579) false = box30129_5_gram61_left := by decide +kernel

private def box30129_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram61_run0 0 0 5 8 (-50321834966579) true).map Grid.toRows)
private def box30129_5_gram61_right : Option (Grid 12) := box30129_5_gram61_rightRows.map Grid.ofRows
private theorem box30129_5_gram61_right_eq : splitChild? row30129Orientation.signs box30129_5_gram61_run0 0 0 5 8 (-50321834966579) true = box30129_5_gram61_right := by decide +kernel

private def box30129_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram61_left.bind (run row30129Orientation.signs 17 0x6582312064b842b886b5b2652194658242b886b5658286b572a5b485b285a2856582))).map Grid.toRows)
private def box30129_5_gram62_run0 : Option (Grid 12) := box30129_5_gram62_run0Rows.map Grid.ofRows
private theorem box30129_5_gram62_run0_eq : (box30129_5_gram61_left.bind (run row30129Orientation.signs 17 0x6582312064b842b886b5b2652194658242b886b5658286b572a5b485b285a2856582)) = box30129_5_gram62_run0 := by decide +kernel

private theorem box30129_5_gram62_run : box30129_5_gram61_left.bind (run row30129Orientation.signs 17 0x6582312064b842b886b5b2652194658242b886b5658286b572a5b485b285a2856582) = box30129_5_gram62_run0 :=
  box30129_5_gram62_run0_eq

private def box30129_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram62_run0 0 0 4 5 (91944236588365) false).map Grid.toRows)
private def box30129_5_gram62_left : Option (Grid 12) := box30129_5_gram62_leftRows.map Grid.ofRows
private theorem box30129_5_gram62_left_eq : splitChild? row30129Orientation.signs box30129_5_gram62_run0 0 0 4 5 (91944236588365) false = box30129_5_gram62_left := by decide +kernel

private def box30129_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram62_run0 0 0 4 5 (91944236588365) true).map Grid.toRows)
private def box30129_5_gram62_right : Option (Grid 12) := box30129_5_gram62_rightRows.map Grid.ofRows
private theorem box30129_5_gram62_right_eq : splitChild? row30129Orientation.signs box30129_5_gram62_run0 0 0 4 5 (91944236588365) true = box30129_5_gram62_right := by decide +kernel

private def box30129_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram62_left.bind (run row30129Orientation.signs 4 0x8542428582544251))).map Grid.toRows)
private def box30129_5_gram63_run0 : Option (Grid 12) := box30129_5_gram63_run0Rows.map Grid.ofRows
private theorem box30129_5_gram63_run0_eq : (box30129_5_gram62_left.bind (run row30129Orientation.signs 4 0x8542428582544251)) = box30129_5_gram63_run0 := by decide +kernel

private theorem box30129_5_gram63_run : box30129_5_gram62_left.bind (run row30129Orientation.signs 4 0x8542428582544251) = box30129_5_gram63_run0 :=
  box30129_5_gram63_run0_eq

def box30129_5_gram63 : Tree 12 := .close 4 0x8542428582544251
private theorem box30129_5_gram63_checked : box30129_5_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram62_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram63_run (by decide +kernel)

private def box30129_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram62_right.bind (run row30129Orientation.signs 32 0x504154707540741071955074756470547063406260524052764250417230321064b942b8b498725470639682406260529842964250213120321042b864b5b485219498547654915464524251))).map Grid.toRows)
private def box30129_5_gram64_run0 : Option (Grid 12) := box30129_5_gram64_run0Rows.map Grid.ofRows
private theorem box30129_5_gram64_run0_eq : (box30129_5_gram62_right.bind (run row30129Orientation.signs 32 0x504154707540741071955074756470547063406260524052764250417230321064b942b8b498725470639682406260529842964250213120321042b864b5b485219498547654915464524251)) = box30129_5_gram64_run0 := by decide +kernel

private def box30129_5_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram64_run0.bind (run row30129Orientation.signs 6 0x504154707540741071955074))).map Grid.toRows)
private def box30129_5_gram64_run32 : Option (Grid 12) := box30129_5_gram64_run32Rows.map Grid.ofRows
private theorem box30129_5_gram64_run32_eq : (box30129_5_gram64_run0.bind (run row30129Orientation.signs 6 0x504154707540741071955074)) = box30129_5_gram64_run32 := by decide +kernel

private theorem box30129_5_gram64_run : box30129_5_gram62_right.bind (run row30129Orientation.signs 38 0x504154707540741071955074756470547063406260524052764250417230321064b942b8b498725470639682406260529842964250213120321042b864b5b485219498547654915464524251) = box30129_5_gram64_run32 :=
  run_from_eq row30129Orientation.signs 32 6 0x504154707540741071955074756470547063406260524052764250417230321064b942b8b498725470639682406260529842964250213120321042b864b5b485219498547654915464524251 box30129_5_gram64_run0_eq (box30129_5_gram64_run32_eq)

def box30129_5_gram64 : Tree 12 := .close 38 0x504154707540741071955074756470547063406260524052764250417230321064b942b8b498725470639682406260529842964250213120321042b864b5b485219498547654915464524251
private theorem box30129_5_gram64_checked : box30129_5_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram62_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram64_run (by decide +kernel)

def box30129_5_gram62 : Tree 12 := .split 17 0x6582312064b842b886b5b2652194658242b886b5658286b572a5b485b285a2856582 4 5 (91944236588365) box30129_5_gram63 box30129_5_gram64
private theorem box30129_5_gram62_checked : box30129_5_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram61_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram62_run box30129_5_gram62_left_eq box30129_5_gram62_right_eq box30129_5_gram63_checked box30129_5_gram64_checked

private def box30129_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram61_right.bind (run row30129Orientation.signs 32 0x654161b86198b1a6a6b586b581b5ba85816598b4b1846582b4828562a6528652b15281526152964285426142984142b8b586b28686b564b5b4856485b285a285658286528152))).map Grid.toRows)
private def box30129_5_gram65_run0 : Option (Grid 12) := box30129_5_gram65_run0Rows.map Grid.ofRows
private theorem box30129_5_gram65_run0_eq : (box30129_5_gram61_right.bind (run row30129Orientation.signs 32 0x654161b86198b1a6a6b586b581b5ba85816598b4b1846582b4828562a6528652b15281526152964285426142984142b8b586b28686b564b5b4856485b285a285658286528152)) = box30129_5_gram65_run0 := by decide +kernel

private def box30129_5_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram65_run0.bind (run row30129Orientation.signs 3 0x654161b86198))).map Grid.toRows)
private def box30129_5_gram65_run32 : Option (Grid 12) := box30129_5_gram65_run32Rows.map Grid.ofRows
private theorem box30129_5_gram65_run32_eq : (box30129_5_gram65_run0.bind (run row30129Orientation.signs 3 0x654161b86198)) = box30129_5_gram65_run32 := by decide +kernel

private theorem box30129_5_gram65_run : box30129_5_gram61_right.bind (run row30129Orientation.signs 35 0x654161b86198b1a6a6b586b581b5ba85816598b4b1846582b4828562a6528652b15281526152964285426142984142b8b586b28686b564b5b4856485b285a285658286528152) = box30129_5_gram65_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x654161b86198b1a6a6b586b581b5ba85816598b4b1846582b4828562a6528652b15281526152964285426142984142b8b586b28686b564b5b4856485b285a285658286528152 box30129_5_gram65_run0_eq (box30129_5_gram65_run32_eq)

def box30129_5_gram65 : Tree 12 := .close 35 0x654161b86198b1a6a6b586b581b5ba85816598b4b1846582b4828562a6528652b15281526152964285426142984142b8b586b28686b564b5b4856485b285a285658286528152
private theorem box30129_5_gram65_checked : box30129_5_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram61_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram65_run (by decide +kernel)

def box30129_5_gram61 : Tree 12 := .split 19 0x6582425164b886b581a421946582425142b886b5b2652194658242b886b5b285b26565828652 5 8 (-50321834966579) box30129_5_gram62 box30129_5_gram65
private theorem box30129_5_gram61_checked : box30129_5_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram60_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram61_run box30129_5_gram61_left_eq box30129_5_gram61_right_eq box30129_5_gram62_checked box30129_5_gram65_checked

private def box30129_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram60_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582))).map Grid.toRows)
private def box30129_5_gram66_run0 : Option (Grid 12) := box30129_5_gram66_run0Rows.map Grid.ofRows
private theorem box30129_5_gram66_run0_eq : (box30129_5_gram60_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582)) = box30129_5_gram66_run0 := by decide +kernel

private theorem box30129_5_gram66_run : box30129_5_gram60_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582) = box30129_5_gram66_run0 :=
  box30129_5_gram66_run0_eq

private def box30129_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram66_run0 0 0 5 8 (-50321834966579) false).map Grid.toRows)
private def box30129_5_gram66_left : Option (Grid 12) := box30129_5_gram66_leftRows.map Grid.ofRows
private theorem box30129_5_gram66_left_eq : splitChild? row30129Orientation.signs box30129_5_gram66_run0 0 0 5 8 (-50321834966579) false = box30129_5_gram66_left := by decide +kernel

private def box30129_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram66_run0 0 0 5 8 (-50321834966579) true).map Grid.toRows)
private def box30129_5_gram66_right : Option (Grid 12) := box30129_5_gram66_rightRows.map Grid.ofRows
private theorem box30129_5_gram66_right_eq : splitChild? row30129Orientation.signs box30129_5_gram66_run0 0 0 5 8 (-50321834966579) true = box30129_5_gram66_right := by decide +kernel

private def box30129_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram66_left.bind (run row30129Orientation.signs 14 0xb485b56254b8b498b2849842425142b8b4982194984242b8b2859852))).map Grid.toRows)
private def box30129_5_gram67_run0 : Option (Grid 12) := box30129_5_gram67_run0Rows.map Grid.ofRows
private theorem box30129_5_gram67_run0_eq : (box30129_5_gram66_left.bind (run row30129Orientation.signs 14 0xb485b56254b8b498b2849842425142b8b4982194984242b8b2859852)) = box30129_5_gram67_run0 := by decide +kernel

private theorem box30129_5_gram67_run : box30129_5_gram66_left.bind (run row30129Orientation.signs 14 0xb485b56254b8b498b2849842425142b8b4982194984242b8b2859852) = box30129_5_gram67_run0 :=
  box30129_5_gram67_run0_eq

def box30129_5_gram67 : Tree 12 := .close 14 0xb485b56254b8b498b2849842425142b8b4982194984242b8b2859852
private theorem box30129_5_gram67_checked : box30129_5_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram67_run (by decide +kernel)

private def box30129_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram66_right.bind (run row30129Orientation.signs 4 0x42b8b485b2854285))).map Grid.toRows)
private def box30129_5_gram68_run0 : Option (Grid 12) := box30129_5_gram68_run0Rows.map Grid.ofRows
private theorem box30129_5_gram68_run0_eq : (box30129_5_gram66_right.bind (run row30129Orientation.signs 4 0x42b8b485b2854285)) = box30129_5_gram68_run0 := by decide +kernel

private theorem box30129_5_gram68_run : box30129_5_gram66_right.bind (run row30129Orientation.signs 4 0x42b8b485b2854285) = box30129_5_gram68_run0 :=
  box30129_5_gram68_run0_eq

def box30129_5_gram68 : Tree 12 := .close 4 0x42b8b485b2854285
private theorem box30129_5_gram68_checked : box30129_5_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram66_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram68_run (by decide +kernel)

def box30129_5_gram66 : Tree 12 := .split 5 0x4251219442b8b2656582 5 8 (-50321834966579) box30129_5_gram67 box30129_5_gram68
private theorem box30129_5_gram66_checked : box30129_5_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram66_run box30129_5_gram66_left_eq box30129_5_gram66_right_eq box30129_5_gram67_checked box30129_5_gram68_checked

def box30129_5_gram60 : Tree 12 := .split 3 0xb49575949154 2 8 (-93160502090558) box30129_5_gram61 box30129_5_gram66
private theorem box30129_5_gram60_checked : box30129_5_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram60_run box30129_5_gram60_left_eq box30129_5_gram60_right_eq box30129_5_gram61_checked box30129_5_gram66_checked

def box30129_5_gram58 : Tree 12 := .split 0 0x0 4 5 (69132184190016) box30129_5_gram59 box30129_5_gram60
private theorem box30129_5_gram58_checked : box30129_5_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram46_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram58_run box30129_5_gram58_left_eq box30129_5_gram58_right_eq box30129_5_gram59_checked box30129_5_gram60_checked

def box30129_5_gram46 : Tree 12 := .split 0 0x0 5 8 (-81660115695471) box30129_5_gram47 box30129_5_gram58
theorem box30129_5_gram46_checked : box30129_5_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram46_run box30129_5_gram46_left_eq box30129_5_gram46_right_eq box30129_5_gram47_checked box30129_5_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
