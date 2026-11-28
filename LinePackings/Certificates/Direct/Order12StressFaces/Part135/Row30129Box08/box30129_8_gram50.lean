module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds

/-! # Gram checks for row 30129 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_8_gram50_run : box30129_8_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram2_right

private def box30129_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram2_right 0 0 5 8 (-83567690755010) false).map Grid.toRows)
private def box30129_8_gram50_left : Option (Grid 12) := box30129_8_gram50_leftRows.map Grid.ofRows
private theorem box30129_8_gram50_left_eq : splitChild? row30129Orientation.signs box30129_8_gram2_right 0 0 5 8 (-83567690755010) false = box30129_8_gram50_left := by decide +kernel

private def box30129_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram2_right 0 0 5 8 (-83567690755010) true).map Grid.toRows)
private def box30129_8_gram50_right : Option (Grid 12) := box30129_8_gram50_rightRows.map Grid.ofRows
private theorem box30129_8_gram50_right_eq : splitChild? row30129Orientation.signs box30129_8_gram2_right 0 0 5 8 (-83567690755010) true = box30129_8_gram50_right := by decide +kernel

private def box30129_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram50_left.bind (run row30129Orientation.signs 5 0x85ba86b5b2a5ba85a285))).map Grid.toRows)
private def box30129_8_gram51_run0 : Option (Grid 12) := box30129_8_gram51_run0Rows.map Grid.ofRows
private theorem box30129_8_gram51_run0_eq : (box30129_8_gram50_left.bind (run row30129Orientation.signs 5 0x85ba86b5b2a5ba85a285)) = box30129_8_gram51_run0 := by decide +kernel

private theorem box30129_8_gram51_run : box30129_8_gram50_left.bind (run row30129Orientation.signs 5 0x85ba86b5b2a5ba85a285) = box30129_8_gram51_run0 :=
  box30129_8_gram51_run0_eq

private def box30129_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram51_run0 0 0 4 5 (71693881273668) false).map Grid.toRows)
private def box30129_8_gram51_left : Option (Grid 12) := box30129_8_gram51_leftRows.map Grid.ofRows
private theorem box30129_8_gram51_left_eq : splitChild? row30129Orientation.signs box30129_8_gram51_run0 0 0 4 5 (71693881273668) false = box30129_8_gram51_left := by decide +kernel

private def box30129_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram51_run0 0 0 4 5 (71693881273668) true).map Grid.toRows)
private def box30129_8_gram51_right : Option (Grid 12) := box30129_8_gram51_rightRows.map Grid.ofRows
private theorem box30129_8_gram51_right_eq : splitChild? row30129Orientation.signs box30129_8_gram51_run0 0 0 4 5 (71693881273668) true = box30129_8_gram51_right := by decide +kernel

private def box30129_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram51_left.bind (run row30129Orientation.signs 6 0x9154985442b872a5b4954295))).map Grid.toRows)
private def box30129_8_gram52_run0 : Option (Grid 12) := box30129_8_gram52_run0Rows.map Grid.ofRows
private theorem box30129_8_gram52_run0_eq : (box30129_8_gram51_left.bind (run row30129Orientation.signs 6 0x9154985442b872a5b4954295)) = box30129_8_gram52_run0 := by decide +kernel

private theorem box30129_8_gram52_run : box30129_8_gram51_left.bind (run row30129Orientation.signs 6 0x9154985442b872a5b4954295) = box30129_8_gram52_run0 :=
  box30129_8_gram52_run0_eq

private def box30129_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram52_run0 0 0 2 8 (-97628811738635) false).map Grid.toRows)
private def box30129_8_gram52_left : Option (Grid 12) := box30129_8_gram52_leftRows.map Grid.ofRows
private theorem box30129_8_gram52_left_eq : splitChild? row30129Orientation.signs box30129_8_gram52_run0 0 0 2 8 (-97628811738635) false = box30129_8_gram52_left := by decide +kernel

private def box30129_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram52_run0 0 0 2 8 (-97628811738635) true).map Grid.toRows)
private def box30129_8_gram52_right : Option (Grid 12) := box30129_8_gram52_rightRows.map Grid.ofRows
private theorem box30129_8_gram52_right_eq : splitChild? row30129Orientation.signs box30129_8_gram52_run0 0 0 2 8 (-97628811738635) true = box30129_8_gram52_right := by decide +kernel

private def box30129_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram52_left.bind (run row30129Orientation.signs 32 0x6073764270417120721042b864b560b5b2657254706350b2b482b562b0624062b052605240527642654250b142b864b5b265b194b2847254b562b062b052654260325021321042b8b49864b5b265b28421546582b56298423120321085ba42b8b498ba85b2849254215486b2b56298425491312064b842b87195b284b254925491545491b4987594219491549842549142b8))).map Grid.toRows)
private def box30129_8_gram53_run0 : Option (Grid 12) := box30129_8_gram53_run0Rows.map Grid.ofRows
private theorem box30129_8_gram53_run0_eq : (box30129_8_gram52_left.bind (run row30129Orientation.signs 32 0x6073764270417120721042b864b560b5b2657254706350b2b482b562b0624062b052605240527642654250b142b864b5b265b194b2847254b562b062b052654260325021321042b8b49864b5b265b28421546582b56298423120321085ba42b8b498ba85b2849254215486b2b56298425491312064b842b87195b284b254925491545491b4987594219491549842549142b8)) = box30129_8_gram53_run0 := by decide +kernel

private def box30129_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram53_run0.bind (run row30129Orientation.signs 32 0x6073764270417120721042b864b560b5b2657254706350b2b482b562b0624062b052605240527642654250b142b864b5b265b194b2847254b562b062b052654260325021321042b8b49864b5b265b2842154))).map Grid.toRows)
private def box30129_8_gram53_run32 : Option (Grid 12) := box30129_8_gram53_run32Rows.map Grid.ofRows
private theorem box30129_8_gram53_run32_eq : (box30129_8_gram53_run0.bind (run row30129Orientation.signs 32 0x6073764270417120721042b864b560b5b2657254706350b2b482b562b0624062b052605240527642654250b142b864b5b265b194b2847254b562b062b052654260325021321042b8b49864b5b265b2842154)) = box30129_8_gram53_run32 := by decide +kernel

private def box30129_8_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram53_run32.bind (run row30129Orientation.signs 9 0x6073764270417120721042b864b560b5b265))).map Grid.toRows)
private def box30129_8_gram53_run64 : Option (Grid 12) := box30129_8_gram53_run64Rows.map Grid.ofRows
private theorem box30129_8_gram53_run64_eq : (box30129_8_gram53_run32.bind (run row30129Orientation.signs 9 0x6073764270417120721042b864b560b5b265)) = box30129_8_gram53_run64 := by decide +kernel

private theorem box30129_8_gram53_run : box30129_8_gram52_left.bind (run row30129Orientation.signs 73 0x6073764270417120721042b864b560b5b2657254706350b2b482b562b0624062b052605240527642654250b142b864b5b265b194b2847254b562b062b052654260325021321042b8b49864b5b265b28421546582b56298423120321085ba42b8b498ba85b2849254215486b2b56298425491312064b842b87195b284b254925491545491b4987594219491549842549142b8) = box30129_8_gram53_run64 :=
  run_from_eq row30129Orientation.signs 32 41 0x6073764270417120721042b864b560b5b2657254706350b2b482b562b0624062b052605240527642654250b142b864b5b265b194b2847254b562b062b052654260325021321042b8b49864b5b265b28421546582b56298423120321085ba42b8b498ba85b2849254215486b2b56298425491312064b842b87195b284b254925491545491b4987594219491549842549142b8 box30129_8_gram53_run0_eq (run_from_eq row30129Orientation.signs 32 9 0x6073764270417120721042b864b560b5b2657254706350b2b482b562b0624062b052605240527642654250b142b864b5b265b194b2847254b562b062b052654260325021321042b8b49864b5b265b2842154 box30129_8_gram53_run32_eq (box30129_8_gram53_run64_eq))

def box30129_8_gram53 : Tree 12 := .close 73 0x6073764270417120721042b864b560b5b2657254706350b2b482b562b0624062b052605240527642654250b142b864b5b265b194b2847254b562b062b052654260325021321042b8b49864b5b265b28421546582b56298423120321085ba42b8b498ba85b2849254215486b2b56298425491312064b842b87195b284b254925491545491b4987594219491549842549142b8
private theorem box30129_8_gram53_checked : box30129_8_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram53_run (by decide +kernel)

private def box30129_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram52_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491))).map Grid.toRows)
private def box30129_8_gram54_run0 : Option (Grid 12) := box30129_8_gram54_run0Rows.map Grid.ofRows
private theorem box30129_8_gram54_run0_eq : (box30129_8_gram52_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491)) = box30129_8_gram54_run0 := by decide +kernel

private theorem box30129_8_gram54_run : box30129_8_gram52_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491) = box30129_8_gram54_run0 :=
  box30129_8_gram54_run0_eq

def box30129_8_gram54 : Tree 12 := .close 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491
private theorem box30129_8_gram54_checked : box30129_8_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram54_run (by decide +kernel)

def box30129_8_gram52 : Tree 12 := .split 6 0x9154985442b872a5b4954295 2 8 (-97628811738635) box30129_8_gram53 box30129_8_gram54
private theorem box30129_8_gram52_checked : box30129_8_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram52_run box30129_8_gram52_left_eq box30129_8_gram52_right_eq box30129_8_gram53_checked box30129_8_gram54_checked

private def box30129_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram51_right.bind (run row30129Orientation.signs 5 0x4251219442b8b4859154))).map Grid.toRows)
private def box30129_8_gram55_run0 : Option (Grid 12) := box30129_8_gram55_run0Rows.map Grid.ofRows
private theorem box30129_8_gram55_run0_eq : (box30129_8_gram51_right.bind (run row30129Orientation.signs 5 0x4251219442b8b4859154)) = box30129_8_gram55_run0 := by decide +kernel

private theorem box30129_8_gram55_run : box30129_8_gram51_right.bind (run row30129Orientation.signs 5 0x4251219442b8b4859154) = box30129_8_gram55_run0 :=
  box30129_8_gram55_run0_eq

private def box30129_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram55_run0 0 0 2 8 (-97628811738635) false).map Grid.toRows)
private def box30129_8_gram55_left : Option (Grid 12) := box30129_8_gram55_leftRows.map Grid.ofRows
private theorem box30129_8_gram55_left_eq : splitChild? row30129Orientation.signs box30129_8_gram55_run0 0 0 2 8 (-97628811738635) false = box30129_8_gram55_left := by decide +kernel

private def box30129_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram55_run0 0 0 2 8 (-97628811738635) true).map Grid.toRows)
private def box30129_8_gram55_right : Option (Grid 12) := box30129_8_gram55_rightRows.map Grid.ofRows
private theorem box30129_8_gram55_right_eq : splitChild? row30129Orientation.signs box30129_8_gram55_run0 0 0 2 8 (-97628811738635) true = box30129_8_gram55_right := by decide +kernel

private def box30129_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram55_left.bind (run row30129Orientation.signs 6 0x42513120219442b865829852))).map Grid.toRows)
private def box30129_8_gram56_run0 : Option (Grid 12) := box30129_8_gram56_run0Rows.map Grid.ofRows
private theorem box30129_8_gram56_run0_eq : (box30129_8_gram55_left.bind (run row30129Orientation.signs 6 0x42513120219442b865829852)) = box30129_8_gram56_run0 := by decide +kernel

private theorem box30129_8_gram56_run : box30129_8_gram55_left.bind (run row30129Orientation.signs 6 0x42513120219442b865829852) = box30129_8_gram56_run0 :=
  box30129_8_gram56_run0_eq

private def box30129_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram56_run0 0 0 5 8 (-111292458142525) false).map Grid.toRows)
private def box30129_8_gram56_left : Option (Grid 12) := box30129_8_gram56_leftRows.map Grid.ofRows
private theorem box30129_8_gram56_left_eq : splitChild? row30129Orientation.signs box30129_8_gram56_run0 0 0 5 8 (-111292458142525) false = box30129_8_gram56_left := by decide +kernel

private def box30129_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram56_run0 0 0 5 8 (-111292458142525) true).map Grid.toRows)
private def box30129_8_gram56_right : Option (Grid 12) := box30129_8_gram56_rightRows.map Grid.ofRows
private theorem box30129_8_gram56_right_eq : splitChild? row30129Orientation.signs box30129_8_gram56_run0 0 0 5 8 (-111292458142525) true = box30129_8_gram56_right := by decide +kernel

private def box30129_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram56_left.bind (run row30129Orientation.signs 32 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85a2857654b0624062b0526052a642654250b1b2a1645185ba42b864b5b2a5ba85a2852194b062a4526152b05265426032b2a1645150213120321085ba61ba42b8a6b564b5a2b5a1b5b2a5ba85a285b29465b2615265423120321085ba42b8b2a5ba85a285b294b194219485ba64b842b8b5a8759886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_8_gram57_run0 : Option (Grid 12) := box30129_8_gram57_run0Rows.map Grid.ofRows
private theorem box30129_8_gram57_run0_eq : (box30129_8_gram56_left.bind (run row30129Orientation.signs 32 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85a2857654b0624062b0526052a642654250b1b2a1645185ba42b864b5b2a5ba85a2852194b062a4526152b05265426032b2a1645150213120321085ba61ba42b8a6b564b5a2b5a1b5b2a5ba85a285b29465b2615265423120321085ba42b8b2a5ba85a285b294b194219485ba64b842b8b5a8759886b5b2a5ba85b485a285b185)) = box30129_8_gram57_run0 := by decide +kernel

private def box30129_8_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram57_run0.bind (run row30129Orientation.signs 32 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85a2857654b0624062b0526052a642654250b1b2a1645185ba42b864b5b2a5ba85a2852194b062a4526152b05265426032b2a1645150213120321085ba61ba42b8))).map Grid.toRows)
private def box30129_8_gram57_run32 : Option (Grid 12) := box30129_8_gram57_run32Rows.map Grid.ofRows
private theorem box30129_8_gram57_run32_eq : (box30129_8_gram57_run0.bind (run row30129Orientation.signs 32 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85a2857654b0624062b0526052a642654250b1b2a1645185ba42b864b5b2a5ba85a2852194b062a4526152b05265426032b2a1645150213120321085ba61ba42b8)) = box30129_8_gram57_run32 := by decide +kernel

private def box30129_8_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram57_run32.bind (run row30129Orientation.signs 32 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85))).map Grid.toRows)
private def box30129_8_gram57_run64 : Option (Grid 12) := box30129_8_gram57_run64Rows.map Grid.ofRows
private theorem box30129_8_gram57_run64_eq : (box30129_8_gram57_run32.bind (run row30129Orientation.signs 32 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85)) = box30129_8_gram57_run64 := by decide +kernel

private def box30129_8_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram57_run64.bind (run row30129Orientation.signs 14 0x509770955074756490737063406290524052764265b150b154616451))).map Grid.toRows)
private def box30129_8_gram57_run96 : Option (Grid 12) := box30129_8_gram57_run96Rows.map Grid.ofRows
private theorem box30129_8_gram57_run96_eq : (box30129_8_gram57_run64.bind (run row30129Orientation.signs 14 0x509770955074756490737063406290524052764265b150b154616451)) = box30129_8_gram57_run96 := by decide +kernel

private theorem box30129_8_gram57_run : box30129_8_gram56_left.bind (run row30129Orientation.signs 110 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85a2857654b0624062b0526052a642654250b1b2a1645185ba42b864b5b2a5ba85a2852194b062a4526152b05265426032b2a1645150213120321085ba61ba42b8a6b564b5a2b5a1b5b2a5ba85a285b29465b2615265423120321085ba42b8b2a5ba85a285b294b194219485ba64b842b8b5a8759886b5b2a5ba85b485a285b185) = box30129_8_gram57_run96 :=
  run_from_eq row30129Orientation.signs 32 78 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85a2857654b0624062b0526052a642654250b1b2a1645185ba42b864b5b2a5ba85a2852194b062a4526152b05265426032b2a1645150213120321085ba61ba42b8a6b564b5a2b5a1b5b2a5ba85a285b29465b2615265423120321085ba42b8b2a5ba85a285b294b194219485ba64b842b8b5a8759886b5b2a5ba85b485a285b185 box30129_8_gram57_run0_eq (run_from_eq row30129Orientation.signs 32 46 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85a2857654b0624062b0526052a642654250b1b2a1645185ba42b864b5b2a5ba85a2852194b062a4526152b05265426032b2a1645150213120321085ba61ba42b8 box30129_8_gram57_run32_eq (run_from_eq row30129Orientation.signs 32 14 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85 box30129_8_gram57_run64_eq (box30129_8_gram57_run96_eq)))

def box30129_8_gram57 : Tree 12 := .close 110 0x509770955074756490737063406290524052764265b150b1546164517230612093a764b560b5b0547063b1a2b0624062a9526052405276426542504250b1b2a1a3616451723061203120321064b5a2b5a1b561b560b5b2a572a5ba85a2857654b0624062b0526052a642654250b1b2a1645185ba42b864b5b2a5ba85a2852194b062a4526152b05265426032b2a1645150213120321085ba61ba42b8a6b564b5a2b5a1b5b2a5ba85a285b29465b2615265423120321085ba42b8b2a5ba85a285b294b194219485ba64b842b8b5a8759886b5b2a5ba85b485a285b185
private theorem box30129_8_gram57_checked : box30129_8_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram57_run (by decide +kernel)

private def box30129_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram56_right.bind (run row30129Orientation.signs 5 0x42b8b2a572a5a285b185))).map Grid.toRows)
private def box30129_8_gram58_run0 : Option (Grid 12) := box30129_8_gram58_run0Rows.map Grid.ofRows
private theorem box30129_8_gram58_run0_eq : (box30129_8_gram56_right.bind (run row30129Orientation.signs 5 0x42b8b2a572a5a285b185)) = box30129_8_gram58_run0 := by decide +kernel

private theorem box30129_8_gram58_run : box30129_8_gram56_right.bind (run row30129Orientation.signs 5 0x42b8b2a572a5a285b185) = box30129_8_gram58_run0 :=
  box30129_8_gram58_run0_eq

private def box30129_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram58_run0 0 0 4 5 (94263702111541) false).map Grid.toRows)
private def box30129_8_gram58_left : Option (Grid 12) := box30129_8_gram58_leftRows.map Grid.ofRows
private theorem box30129_8_gram58_left_eq : splitChild? row30129Orientation.signs box30129_8_gram58_run0 0 0 4 5 (94263702111541) false = box30129_8_gram58_left := by decide +kernel

private def box30129_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram58_run0 0 0 4 5 (94263702111541) true).map Grid.toRows)
private def box30129_8_gram58_right : Option (Grid 12) := box30129_8_gram58_rightRows.map Grid.ofRows
private theorem box30129_8_gram58_right_eq : splitChild? row30129Orientation.signs box30129_8_gram58_run0 0 0 4 5 (94263702111541) true = box30129_8_gram58_right := by decide +kernel

private def box30129_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram58_left.bind (run row30129Orientation.signs 32 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b062406260524052764250b172303120321042b864b5b265b194b2847254706386b2b1a26582b482b562b062b0526052764250b1502142b864b5a2b5b265b194b2847254215486b2b1a26582b482b562b062b052603250213120321042b8a2b5ba85b265b284215486b26582b5623120321064b842b8b284215486b242b8b284b4987594b29498424251))).map Grid.toRows)
private def box30129_8_gram59_run0 : Option (Grid 12) := box30129_8_gram59_run0Rows.map Grid.ofRows
private theorem box30129_8_gram59_run0_eq : (box30129_8_gram58_left.bind (run row30129Orientation.signs 32 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b062406260524052764250b172303120321042b864b5b265b194b2847254706386b2b1a26582b482b562b062b0526052764250b1502142b864b5a2b5b265b194b2847254215486b2b1a26582b482b562b062b052603250213120321042b8a2b5ba85b265b284215486b26582b5623120321064b842b8b284215486b242b8b284b4987594b29498424251)) = box30129_8_gram59_run0 := by decide +kernel

private def box30129_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram59_run0.bind (run row30129Orientation.signs 32 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b062406260524052764250b172303120321042b864b5b265b194b2847254706386b2b1a26582b482b562b062b0526052764250b1502142b864b5a2b5b265b194b2847254215486b2b1a2))).map Grid.toRows)
private def box30129_8_gram59_run32 : Option (Grid 12) := box30129_8_gram59_run32Rows.map Grid.ofRows
private theorem box30129_8_gram59_run32_eq : (box30129_8_gram59_run0.bind (run row30129Orientation.signs 32 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b062406260524052764250b172303120321042b864b5b265b194b2847254706386b2b1a26582b482b562b062b0526052764250b1502142b864b5a2b5b265b194b2847254215486b2b1a2)) = box30129_8_gram59_run32 := by decide +kernel

private def box30129_8_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram59_run32.bind (run row30129Orientation.signs 32 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b0624062605240527642))).map Grid.toRows)
private def box30129_8_gram59_run64 : Option (Grid 12) := box30129_8_gram59_run64Rows.map Grid.ofRows
private theorem box30129_8_gram59_run64_eq : (box30129_8_gram59_run32.bind (run row30129Orientation.signs 32 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b0624062605240527642)) = box30129_8_gram59_run64 := by decide +kernel

private def box30129_8_gram59_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram59_run64.bind (run row30129Orientation.signs 6 0x50b660b550747564b0546073))).map Grid.toRows)
private def box30129_8_gram59_run96 : Option (Grid 12) := box30129_8_gram59_run96Rows.map Grid.ofRows
private theorem box30129_8_gram59_run96_eq : (box30129_8_gram59_run64.bind (run row30129Orientation.signs 6 0x50b660b550747564b0546073)) = box30129_8_gram59_run96 := by decide +kernel

private theorem box30129_8_gram59_run : box30129_8_gram58_left.bind (run row30129Orientation.signs 102 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b062406260524052764250b172303120321042b864b5b265b194b2847254706386b2b1a26582b482b562b062b0526052764250b1502142b864b5a2b5b265b194b2847254215486b2b1a26582b482b562b062b052603250213120321042b8a2b5ba85b265b284215486b26582b5623120321064b842b8b284215486b242b8b284b4987594b29498424251) = box30129_8_gram59_run96 :=
  run_from_eq row30129Orientation.signs 32 70 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b062406260524052764250b172303120321042b864b5b265b194b2847254706386b2b1a26582b482b562b062b0526052764250b1502142b864b5a2b5b265b194b2847254215486b2b1a26582b482b562b062b052603250213120321042b8a2b5ba85b265b284215486b26582b5623120321064b842b8b284215486b242b8b284b4987594b29498424251 box30129_8_gram59_run0_eq (run_from_eq row30129Orientation.signs 32 38 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b062406260524052764250b172303120321042b864b5b265b194b2847254706386b2b1a26582b482b562b062b0526052764250b1502142b864b5a2b5b265b194b2847254215486b2b1a2 box30129_8_gram59_run32_eq (run_from_eq row30129Orientation.signs 32 6 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b0624062605240527642 box30129_8_gram59_run64_eq (box30129_8_gram59_run96_eq)))

def box30129_8_gram59 : Tree 12 := .close 102 0x50b660b550747564b05460737063b562b4624062405276426542504264515041645072306120321042b864b560b5b265b28472542154b054706350b26582b482b562b062406260524052764250b172303120321042b864b5b265b194b2847254706386b2b1a26582b482b562b062b0526052764250b1502142b864b5a2b5b265b194b2847254215486b2b1a26582b482b562b062b052603250213120321042b8a2b5ba85b265b284215486b26582b5623120321064b842b8b284215486b242b8b284b4987594b29498424251
private theorem box30129_8_gram59_checked : box30129_8_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram58_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram59_run (by decide +kernel)

private def box30129_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram58_right.bind (run row30129Orientation.signs 32 0x21b661b5b265b16565b4b1946154b462654264516450612042b864b560b540b5b265b0546582b562b062b05240525042603250b1321064b82194b28486b2b562b062b05260323120321042b8b194b284502131203210b498b2942194915498424251))).map Grid.toRows)
private def box30129_8_gram60_run0 : Option (Grid 12) := box30129_8_gram60_run0Rows.map Grid.ofRows
private theorem box30129_8_gram60_run0_eq : (box30129_8_gram58_right.bind (run row30129Orientation.signs 32 0x21b661b5b265b16565b4b1946154b462654264516450612042b864b560b540b5b265b0546582b562b062b05240525042603250b1321064b82194b28486b2b562b062b05260323120321042b8b194b284502131203210b498b2942194915498424251)) = box30129_8_gram60_run0 := by decide +kernel

private def box30129_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram60_run0.bind (run row30129Orientation.signs 17 0x21b661b5b265b16565b4b1946154b462654264516450612042b864b560b540b5b265))).map Grid.toRows)
private def box30129_8_gram60_run32 : Option (Grid 12) := box30129_8_gram60_run32Rows.map Grid.ofRows
private theorem box30129_8_gram60_run32_eq : (box30129_8_gram60_run0.bind (run row30129Orientation.signs 17 0x21b661b5b265b16565b4b1946154b462654264516450612042b864b560b540b5b265)) = box30129_8_gram60_run32 := by decide +kernel

private theorem box30129_8_gram60_run : box30129_8_gram58_right.bind (run row30129Orientation.signs 49 0x21b661b5b265b16565b4b1946154b462654264516450612042b864b560b540b5b265b0546582b562b062b05240525042603250b1321064b82194b28486b2b562b062b05260323120321042b8b194b284502131203210b498b2942194915498424251) = box30129_8_gram60_run32 :=
  run_from_eq row30129Orientation.signs 32 17 0x21b661b5b265b16565b4b1946154b462654264516450612042b864b560b540b5b265b0546582b562b062b05240525042603250b1321064b82194b28486b2b562b062b05260323120321042b8b194b284502131203210b498b2942194915498424251 box30129_8_gram60_run0_eq (box30129_8_gram60_run32_eq)

def box30129_8_gram60 : Tree 12 := .close 49 0x21b661b5b265b16565b4b1946154b462654264516450612042b864b560b540b5b265b0546582b562b062b05240525042603250b1321064b82194b28486b2b562b062b05260323120321042b8b194b284502131203210b498b2942194915498424251
private theorem box30129_8_gram60_checked : box30129_8_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram60_run (by decide +kernel)

def box30129_8_gram58 : Tree 12 := .split 5 0x42b8b2a572a5a285b185 4 5 (94263702111541) box30129_8_gram59 box30129_8_gram60
private theorem box30129_8_gram58_checked : box30129_8_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram58_run box30129_8_gram58_left_eq box30129_8_gram58_right_eq box30129_8_gram59_checked box30129_8_gram60_checked

def box30129_8_gram56 : Tree 12 := .split 6 0x42513120219442b865829852 5 8 (-111292458142525) box30129_8_gram57 box30129_8_gram58
private theorem box30129_8_gram56_checked : box30129_8_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram55_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram56_run box30129_8_gram56_left_eq box30129_8_gram56_right_eq box30129_8_gram57_checked box30129_8_gram58_checked

private def box30129_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram55_right.bind (run row30129Orientation.signs 12 0x82b5b28442b882b5b284425142b82194b28442b8b2a5a285))).map Grid.toRows)
private def box30129_8_gram61_run0 : Option (Grid 12) := box30129_8_gram61_run0Rows.map Grid.ofRows
private theorem box30129_8_gram61_run0_eq : (box30129_8_gram55_right.bind (run row30129Orientation.signs 12 0x82b5b28442b882b5b284425142b82194b28442b8b2a5a285)) = box30129_8_gram61_run0 := by decide +kernel

private theorem box30129_8_gram61_run : box30129_8_gram55_right.bind (run row30129Orientation.signs 12 0x82b5b28442b882b5b284425142b82194b28442b8b2a5a285) = box30129_8_gram61_run0 :=
  box30129_8_gram61_run0_eq

def box30129_8_gram61 : Tree 12 := .close 12 0x82b5b28442b882b5b284425142b82194b28442b8b2a5a285
private theorem box30129_8_gram61_checked : box30129_8_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram61_run (by decide +kernel)

def box30129_8_gram55 : Tree 12 := .split 5 0x4251219442b8b4859154 2 8 (-97628811738635) box30129_8_gram56 box30129_8_gram61
private theorem box30129_8_gram55_checked : box30129_8_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram55_run box30129_8_gram55_left_eq box30129_8_gram55_right_eq box30129_8_gram56_checked box30129_8_gram61_checked

def box30129_8_gram51 : Tree 12 := .split 5 0x85ba86b5b2a5ba85a285 4 5 (71693881273668) box30129_8_gram52 box30129_8_gram55
private theorem box30129_8_gram51_checked : box30129_8_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram51_run box30129_8_gram51_left_eq box30129_8_gram51_right_eq box30129_8_gram52_checked box30129_8_gram55_checked

private theorem box30129_8_gram62_run : box30129_8_gram50_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram50_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram50_right

private def box30129_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram50_right 0 0 4 5 (71693881273668) false).map Grid.toRows)
private def box30129_8_gram62_left : Option (Grid 12) := box30129_8_gram62_leftRows.map Grid.ofRows
private theorem box30129_8_gram62_left_eq : splitChild? row30129Orientation.signs box30129_8_gram50_right 0 0 4 5 (71693881273668) false = box30129_8_gram62_left := by decide +kernel

private def box30129_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram50_right 0 0 4 5 (71693881273668) true).map Grid.toRows)
private def box30129_8_gram62_right : Option (Grid 12) := box30129_8_gram62_rightRows.map Grid.ofRows
private theorem box30129_8_gram62_right_eq : splitChild? row30129Orientation.signs box30129_8_gram50_right 0 0 4 5 (71693881273668) true = box30129_8_gram62_right := by decide +kernel

private def box30129_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram62_left.bind (run row30129Orientation.signs 14 0x8574875487b974b9b48798b475b4b784b754875454b9b495b4857594))).map Grid.toRows)
private def box30129_8_gram63_run0 : Option (Grid 12) := box30129_8_gram63_run0Rows.map Grid.ofRows
private theorem box30129_8_gram63_run0_eq : (box30129_8_gram62_left.bind (run row30129Orientation.signs 14 0x8574875487b974b9b48798b475b4b784b754875454b9b495b4857594)) = box30129_8_gram63_run0 := by decide +kernel

private theorem box30129_8_gram63_run : box30129_8_gram62_left.bind (run row30129Orientation.signs 14 0x8574875487b974b9b48798b475b4b784b754875454b9b495b4857594) = box30129_8_gram63_run0 :=
  box30129_8_gram63_run0_eq

def box30129_8_gram63 : Tree 12 := .close 14 0x8574875487b974b9b48798b475b4b784b754875454b9b495b4857594
private theorem box30129_8_gram63_checked : box30129_8_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram62_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram63_run (by decide +kernel)

private def box30129_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram62_right.bind (run row30129Orientation.signs 4 0xb48581a475949154))).map Grid.toRows)
private def box30129_8_gram64_run0 : Option (Grid 12) := box30129_8_gram64_run0Rows.map Grid.ofRows
private theorem box30129_8_gram64_run0_eq : (box30129_8_gram62_right.bind (run row30129Orientation.signs 4 0xb48581a475949154)) = box30129_8_gram64_run0 := by decide +kernel

private theorem box30129_8_gram64_run : box30129_8_gram62_right.bind (run row30129Orientation.signs 4 0xb48581a475949154) = box30129_8_gram64_run0 :=
  box30129_8_gram64_run0_eq

private def box30129_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram64_run0 0 0 2 8 (-97628811738635) false).map Grid.toRows)
private def box30129_8_gram64_left : Option (Grid 12) := box30129_8_gram64_leftRows.map Grid.ofRows
private theorem box30129_8_gram64_left_eq : splitChild? row30129Orientation.signs box30129_8_gram64_run0 0 0 2 8 (-97628811738635) false = box30129_8_gram64_left := by decide +kernel

private def box30129_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram64_run0 0 0 2 8 (-97628811738635) true).map Grid.toRows)
private def box30129_8_gram64_right : Option (Grid 12) := box30129_8_gram64_rightRows.map Grid.ofRows
private theorem box30129_8_gram64_right_eq : splitChild? row30129Orientation.signs box30129_8_gram64_run0 0 0 2 8 (-97628811738635) true = box30129_8_gram64_right := by decide +kernel

private def box30129_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram64_left.bind (run row30129Orientation.signs 5 0x42b886b5b26565828652))).map Grid.toRows)
private def box30129_8_gram65_run0 : Option (Grid 12) := box30129_8_gram65_run0Rows.map Grid.ofRows
private theorem box30129_8_gram65_run0_eq : (box30129_8_gram64_left.bind (run row30129Orientation.signs 5 0x42b886b5b26565828652)) = box30129_8_gram65_run0 := by decide +kernel

private theorem box30129_8_gram65_run : box30129_8_gram64_left.bind (run row30129Orientation.signs 5 0x42b886b5b26565828652) = box30129_8_gram65_run0 :=
  box30129_8_gram65_run0_eq

private def box30129_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram65_run0 0 0 5 8 (-52899362576551) false).map Grid.toRows)
private def box30129_8_gram65_left : Option (Grid 12) := box30129_8_gram65_leftRows.map Grid.ofRows
private theorem box30129_8_gram65_left_eq : splitChild? row30129Orientation.signs box30129_8_gram65_run0 0 0 5 8 (-52899362576551) false = box30129_8_gram65_left := by decide +kernel

private def box30129_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram65_run0 0 0 5 8 (-52899362576551) true).map Grid.toRows)
private def box30129_8_gram65_right : Option (Grid 12) := box30129_8_gram65_rightRows.map Grid.ofRows
private theorem box30129_8_gram65_right_eq : splitChild? row30129Orientation.signs box30129_8_gram65_run0 0 0 5 8 (-52899362576551) true = box30129_8_gram65_right := by decide +kernel

private def box30129_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram65_left.bind (run row30129Orientation.signs 17 0x64b82194658242b886b5b265658286b5658286b5658286b572a5b485b285a2856582))).map Grid.toRows)
private def box30129_8_gram66_run0 : Option (Grid 12) := box30129_8_gram66_run0Rows.map Grid.ofRows
private theorem box30129_8_gram66_run0_eq : (box30129_8_gram65_left.bind (run row30129Orientation.signs 17 0x64b82194658242b886b5b265658286b5658286b5658286b572a5b485b285a2856582)) = box30129_8_gram66_run0 := by decide +kernel

private theorem box30129_8_gram66_run : box30129_8_gram65_left.bind (run row30129Orientation.signs 17 0x64b82194658242b886b5b265658286b5658286b5658286b572a5b485b285a2856582) = box30129_8_gram66_run0 :=
  box30129_8_gram66_run0_eq

private def box30129_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram66_run0 0 0 4 5 (94263702111541) false).map Grid.toRows)
private def box30129_8_gram66_left : Option (Grid 12) := box30129_8_gram66_leftRows.map Grid.ofRows
private theorem box30129_8_gram66_left_eq : splitChild? row30129Orientation.signs box30129_8_gram66_run0 0 0 4 5 (94263702111541) false = box30129_8_gram66_left := by decide +kernel

private def box30129_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram66_run0 0 0 4 5 (94263702111541) true).map Grid.toRows)
private def box30129_8_gram66_right : Option (Grid 12) := box30129_8_gram66_rightRows.map Grid.ofRows
private theorem box30129_8_gram66_right_eq : splitChild? row30129Orientation.signs box30129_8_gram66_run0 0 0 4 5 (94263702111541) true = box30129_8_gram66_right := by decide +kernel

private def box30129_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram66_left.bind (run row30129Orientation.signs 6 0x825454828542428582544251))).map Grid.toRows)
private def box30129_8_gram67_run0 : Option (Grid 12) := box30129_8_gram67_run0Rows.map Grid.ofRows
private theorem box30129_8_gram67_run0_eq : (box30129_8_gram66_left.bind (run row30129Orientation.signs 6 0x825454828542428582544251)) = box30129_8_gram67_run0 := by decide +kernel

private theorem box30129_8_gram67_run : box30129_8_gram66_left.bind (run row30129Orientation.signs 6 0x825454828542428582544251) = box30129_8_gram67_run0 :=
  box30129_8_gram67_run0_eq

def box30129_8_gram67 : Tree 12 := .close 6 0x825454828542428582544251
private theorem box30129_8_gram67_checked : box30129_8_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram67_run (by decide +kernel)

private def box30129_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram66_right.bind (run row30129Orientation.signs 32 0x7054706360b2b0624062b0524052764264515041645072306120321042b864b5b284725460547063b48240626052405150413120321064b842b8b498765421544062605298425042405150213120321042b864b5b48521949854915464524251))).map Grid.toRows)
private def box30129_8_gram68_run0 : Option (Grid 12) := box30129_8_gram68_run0Rows.map Grid.ofRows
private theorem box30129_8_gram68_run0_eq : (box30129_8_gram66_right.bind (run row30129Orientation.signs 32 0x7054706360b2b0624062b0524052764264515041645072306120321042b864b5b284725460547063b48240626052405150413120321064b842b8b498765421544062605298425042405150213120321042b864b5b48521949854915464524251)) = box30129_8_gram68_run0 := by decide +kernel

private def box30129_8_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram68_run0.bind (run row30129Orientation.signs 16 0x7054706360b2b0624062b0524052764264515041645072306120321042b864b5))).map Grid.toRows)
private def box30129_8_gram68_run32 : Option (Grid 12) := box30129_8_gram68_run32Rows.map Grid.ofRows
private theorem box30129_8_gram68_run32_eq : (box30129_8_gram68_run0.bind (run row30129Orientation.signs 16 0x7054706360b2b0624062b0524052764264515041645072306120321042b864b5)) = box30129_8_gram68_run32 := by decide +kernel

private theorem box30129_8_gram68_run : box30129_8_gram66_right.bind (run row30129Orientation.signs 48 0x7054706360b2b0624062b0524052764264515041645072306120321042b864b5b284725460547063b48240626052405150413120321064b842b8b498765421544062605298425042405150213120321042b864b5b48521949854915464524251) = box30129_8_gram68_run32 :=
  run_from_eq row30129Orientation.signs 32 16 0x7054706360b2b0624062b0524052764264515041645072306120321042b864b5b284725460547063b48240626052405150413120321064b842b8b498765421544062605298425042405150213120321042b864b5b48521949854915464524251 box30129_8_gram68_run0_eq (box30129_8_gram68_run32_eq)

def box30129_8_gram68 : Tree 12 := .close 48 0x7054706360b2b0624062b0524052764264515041645072306120321042b864b5b284725460547063b48240626052405150413120321064b842b8b498765421544062605298425042405150213120321042b864b5b48521949854915464524251
private theorem box30129_8_gram68_checked : box30129_8_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram68_run (by decide +kernel)

def box30129_8_gram66 : Tree 12 := .split 17 0x64b82194658242b886b5b265658286b5658286b5658286b572a5b485b285a2856582 4 5 (94263702111541) box30129_8_gram67 box30129_8_gram68
private theorem box30129_8_gram66_checked : box30129_8_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram66_run box30129_8_gram66_left_eq box30129_8_gram66_right_eq box30129_8_gram67_checked box30129_8_gram68_checked

private def box30129_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram65_right.bind (run row30129Orientation.signs 32 0x81b6b186b185618581658194b1849184658285628652815261526142425142b8b48786b5648598b481a42194b7546582425164b842b8b28686b5b485a485b285219465828652))).map Grid.toRows)
private def box30129_8_gram69_run0 : Option (Grid 12) := box30129_8_gram69_run0Rows.map Grid.ofRows
private theorem box30129_8_gram69_run0_eq : (box30129_8_gram65_right.bind (run row30129Orientation.signs 32 0x81b6b186b185618581658194b1849184658285628652815261526142425142b8b48786b5648598b481a42194b7546582425164b842b8b28686b5b485a485b285219465828652)) = box30129_8_gram69_run0 := by decide +kernel

private def box30129_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram69_run0.bind (run row30129Orientation.signs 3 0x81b6b186b185))).map Grid.toRows)
private def box30129_8_gram69_run32 : Option (Grid 12) := box30129_8_gram69_run32Rows.map Grid.ofRows
private theorem box30129_8_gram69_run32_eq : (box30129_8_gram69_run0.bind (run row30129Orientation.signs 3 0x81b6b186b185)) = box30129_8_gram69_run32 := by decide +kernel

private theorem box30129_8_gram69_run : box30129_8_gram65_right.bind (run row30129Orientation.signs 35 0x81b6b186b185618581658194b1849184658285628652815261526142425142b8b48786b5648598b481a42194b7546582425164b842b8b28686b5b485a485b285219465828652) = box30129_8_gram69_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x81b6b186b185618581658194b1849184658285628652815261526142425142b8b48786b5648598b481a42194b7546582425164b842b8b28686b5b485a485b285219465828652 box30129_8_gram69_run0_eq (box30129_8_gram69_run32_eq)

def box30129_8_gram69 : Tree 12 := .close 35 0x81b6b186b185618581658194b1849184658285628652815261526142425142b8b48786b5648598b481a42194b7546582425164b842b8b28686b5b485a485b285219465828652
private theorem box30129_8_gram69_checked : box30129_8_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram69_run (by decide +kernel)

def box30129_8_gram65 : Tree 12 := .split 5 0x42b886b5b26565828652 5 8 (-52899362576551) box30129_8_gram66 box30129_8_gram69
private theorem box30129_8_gram65_checked : box30129_8_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram65_run box30129_8_gram65_left_eq box30129_8_gram65_right_eq box30129_8_gram66_checked box30129_8_gram69_checked

private def box30129_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram64_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582))).map Grid.toRows)
private def box30129_8_gram70_run0 : Option (Grid 12) := box30129_8_gram70_run0Rows.map Grid.ofRows
private theorem box30129_8_gram70_run0_eq : (box30129_8_gram64_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582)) = box30129_8_gram70_run0 := by decide +kernel

private theorem box30129_8_gram70_run : box30129_8_gram64_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582) = box30129_8_gram70_run0 :=
  box30129_8_gram70_run0_eq

private def box30129_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram70_run0 0 0 5 8 (-52899362576551) false).map Grid.toRows)
private def box30129_8_gram70_left : Option (Grid 12) := box30129_8_gram70_leftRows.map Grid.ofRows
private theorem box30129_8_gram70_left_eq : splitChild? row30129Orientation.signs box30129_8_gram70_run0 0 0 5 8 (-52899362576551) false = box30129_8_gram70_left := by decide +kernel

private def box30129_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram70_run0 0 0 5 8 (-52899362576551) true).map Grid.toRows)
private def box30129_8_gram70_right : Option (Grid 12) := box30129_8_gram70_rightRows.map Grid.ofRows
private theorem box30129_8_gram70_right_eq : splitChild? row30129Orientation.signs box30129_8_gram70_run0 0 0 5 8 (-52899362576551) true = box30129_8_gram70_right := by decide +kernel

private def box30129_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram70_left.bind (run row30129Orientation.signs 32 0x542154b842b8b49882b521b5b265b194b284b1846582b56281529842425154b8b49881b52194b284b18486b2b5628152984242b82194b284425142b8b4982194984242b8b2859852))).map Grid.toRows)
private def box30129_8_gram71_run0 : Option (Grid 12) := box30129_8_gram71_run0Rows.map Grid.ofRows
private theorem box30129_8_gram71_run0_eq : (box30129_8_gram70_left.bind (run row30129Orientation.signs 32 0x542154b842b8b49882b521b5b265b194b284b1846582b56281529842425154b8b49881b52194b284b18486b2b5628152984242b82194b284425142b8b4982194984242b8b2859852)) = box30129_8_gram71_run0 := by decide +kernel

private def box30129_8_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram71_run0.bind (run row30129Orientation.signs 4 0x542154b842b8b498))).map Grid.toRows)
private def box30129_8_gram71_run32 : Option (Grid 12) := box30129_8_gram71_run32Rows.map Grid.ofRows
private theorem box30129_8_gram71_run32_eq : (box30129_8_gram71_run0.bind (run row30129Orientation.signs 4 0x542154b842b8b498)) = box30129_8_gram71_run32 := by decide +kernel

private theorem box30129_8_gram71_run : box30129_8_gram70_left.bind (run row30129Orientation.signs 36 0x542154b842b8b49882b521b5b265b194b284b1846582b56281529842425154b8b49881b52194b284b18486b2b5628152984242b82194b284425142b8b4982194984242b8b2859852) = box30129_8_gram71_run32 :=
  run_from_eq row30129Orientation.signs 32 4 0x542154b842b8b49882b521b5b265b194b284b1846582b56281529842425154b8b49881b52194b284b18486b2b5628152984242b82194b284425142b8b4982194984242b8b2859852 box30129_8_gram71_run0_eq (box30129_8_gram71_run32_eq)

def box30129_8_gram71 : Tree 12 := .close 36 0x542154b842b8b49882b521b5b265b194b284b1846582b56281529842425154b8b49881b52194b284b18486b2b5628152984242b82194b284425142b8b4982194984242b8b2859852
private theorem box30129_8_gram71_checked : box30129_8_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram71_run (by decide +kernel)

private def box30129_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram70_right.bind (run row30129Orientation.signs 7 0xb9849842984142b8b485b2858152))).map Grid.toRows)
private def box30129_8_gram72_run0 : Option (Grid 12) := box30129_8_gram72_run0Rows.map Grid.ofRows
private theorem box30129_8_gram72_run0_eq : (box30129_8_gram70_right.bind (run row30129Orientation.signs 7 0xb9849842984142b8b485b2858152)) = box30129_8_gram72_run0 := by decide +kernel

private theorem box30129_8_gram72_run : box30129_8_gram70_right.bind (run row30129Orientation.signs 7 0xb9849842984142b8b485b2858152) = box30129_8_gram72_run0 :=
  box30129_8_gram72_run0_eq

def box30129_8_gram72 : Tree 12 := .close 7 0xb9849842984142b8b485b2858152
private theorem box30129_8_gram72_checked : box30129_8_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram70_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram72_run (by decide +kernel)

def box30129_8_gram70 : Tree 12 := .split 6 0x21944251219442b8b2656582 5 8 (-52899362576551) box30129_8_gram71 box30129_8_gram72
private theorem box30129_8_gram70_checked : box30129_8_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram64_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram70_run box30129_8_gram70_left_eq box30129_8_gram70_right_eq box30129_8_gram71_checked box30129_8_gram72_checked

def box30129_8_gram64 : Tree 12 := .split 4 0xb48581a475949154 2 8 (-97628811738635) box30129_8_gram65 box30129_8_gram70
private theorem box30129_8_gram64_checked : box30129_8_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram62_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram64_run box30129_8_gram64_left_eq box30129_8_gram64_right_eq box30129_8_gram65_checked box30129_8_gram70_checked

def box30129_8_gram62 : Tree 12 := .split 0 0x0 4 5 (71693881273668) box30129_8_gram63 box30129_8_gram64
private theorem box30129_8_gram62_checked : box30129_8_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram62_run box30129_8_gram62_left_eq box30129_8_gram62_right_eq box30129_8_gram63_checked box30129_8_gram64_checked

def box30129_8_gram50 : Tree 12 := .split 0 0x0 5 8 (-83567690755010) box30129_8_gram51 box30129_8_gram62
theorem box30129_8_gram50_checked : box30129_8_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram50_run box30129_8_gram50_left_eq box30129_8_gram50_right_eq box30129_8_gram51_checked box30129_8_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
