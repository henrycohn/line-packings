module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

/-! # Gram checks for row 30129 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_7_gram46_run : box30129_7_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram2_right

private def box30129_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram2_right 0 0 5 8 (-82930053760888) false).map Grid.toRows)
private def box30129_7_gram46_left : Option (Grid 12) := box30129_7_gram46_leftRows.map Grid.ofRows
private theorem box30129_7_gram46_left_eq : splitChild? row30129Orientation.signs box30129_7_gram2_right 0 0 5 8 (-82930053760888) false = box30129_7_gram46_left := by decide +kernel

private def box30129_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram2_right 0 0 5 8 (-82930053760888) true).map Grid.toRows)
private def box30129_7_gram46_right : Option (Grid 12) := box30129_7_gram46_rightRows.map Grid.ofRows
private theorem box30129_7_gram46_right_eq : splitChild? row30129Orientation.signs box30129_7_gram2_right 0 0 5 8 (-82930053760888) true = box30129_7_gram46_right := by decide +kernel

private def box30129_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram46_left.bind (run row30129Orientation.signs 11 0x85ba42b8b2a5ba85a28585baba8585ba86b5ba85b485))).map Grid.toRows)
private def box30129_7_gram47_run0 : Option (Grid 12) := box30129_7_gram47_run0Rows.map Grid.ofRows
private theorem box30129_7_gram47_run0_eq : (box30129_7_gram46_left.bind (run row30129Orientation.signs 11 0x85ba42b8b2a5ba85a28585baba8585ba86b5ba85b485)) = box30129_7_gram47_run0 := by decide +kernel

private theorem box30129_7_gram47_run : box30129_7_gram46_left.bind (run row30129Orientation.signs 11 0x85ba42b8b2a5ba85a28585baba8585ba86b5ba85b485) = box30129_7_gram47_run0 :=
  box30129_7_gram47_run0_eq

private def box30129_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram47_run0 0 0 4 5 (70838004121503) false).map Grid.toRows)
private def box30129_7_gram47_left : Option (Grid 12) := box30129_7_gram47_leftRows.map Grid.ofRows
private theorem box30129_7_gram47_left_eq : splitChild? row30129Orientation.signs box30129_7_gram47_run0 0 0 4 5 (70838004121503) false = box30129_7_gram47_left := by decide +kernel

private def box30129_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram47_run0 0 0 4 5 (70838004121503) true).map Grid.toRows)
private def box30129_7_gram47_right : Option (Grid 12) := box30129_7_gram47_rightRows.map Grid.ofRows
private theorem box30129_7_gram47_right_eq : splitChild? row30129Orientation.signs box30129_7_gram47_run0 0 0 4 5 (70838004121503) true = box30129_7_gram47_right := by decide +kernel

private def box30129_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram47_left.bind (run row30129Orientation.signs 6 0x9854915442b872a5b4954295))).map Grid.toRows)
private def box30129_7_gram48_run0 : Option (Grid 12) := box30129_7_gram48_run0Rows.map Grid.ofRows
private theorem box30129_7_gram48_run0_eq : (box30129_7_gram47_left.bind (run row30129Orientation.signs 6 0x9854915442b872a5b4954295)) = box30129_7_gram48_run0 := by decide +kernel

private theorem box30129_7_gram48_run : box30129_7_gram47_left.bind (run row30129Orientation.signs 6 0x9854915442b872a5b4954295) = box30129_7_gram48_run0 :=
  box30129_7_gram48_run0_eq

private def box30129_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram48_run0 0 0 2 8 (-96117658226420) false).map Grid.toRows)
private def box30129_7_gram48_left : Option (Grid 12) := box30129_7_gram48_leftRows.map Grid.ofRows
private theorem box30129_7_gram48_left_eq : splitChild? row30129Orientation.signs box30129_7_gram48_run0 0 0 2 8 (-96117658226420) false = box30129_7_gram48_left := by decide +kernel

private def box30129_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram48_run0 0 0 2 8 (-96117658226420) true).map Grid.toRows)
private def box30129_7_gram48_right : Option (Grid 12) := box30129_7_gram48_rightRows.map Grid.ofRows
private theorem box30129_7_gram48_right_eq : splitChild? row30129Orientation.signs box30129_7_gram48_run0 0 0 2 8 (-96117658226420) true = box30129_7_gram48_right := by decide +kernel

private def box30129_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram48_left.bind (run row30129Orientation.signs 32 0x607360b2b0526052764250b17041723071207210321042b864b5b265b1942194b28472547063b062406260527642654250b15021312042b8b49864b5b265b194b284725421546582b562b06298426032321085ba64b842b8b498ba85b2849254215486b2b56298423120321042b8b284b254925421545491b4982194915498425491317042b871957594))).map Grid.toRows)
private def box30129_7_gram49_run0 : Option (Grid 12) := box30129_7_gram49_run0Rows.map Grid.ofRows
private theorem box30129_7_gram49_run0_eq : (box30129_7_gram48_left.bind (run row30129Orientation.signs 32 0x607360b2b0526052764250b17041723071207210321042b864b5b265b1942194b28472547063b062406260527642654250b15021312042b8b49864b5b265b194b284725421546582b562b06298426032321085ba64b842b8b498ba85b2849254215486b2b56298423120321042b8b284b254925421545491b4982194915498425491317042b871957594)) = box30129_7_gram49_run0 := by decide +kernel

private def box30129_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram49_run0.bind (run row30129Orientation.signs 32 0x607360b2b0526052764250b17041723071207210321042b864b5b265b1942194b28472547063b062406260527642654250b15021312042b8b49864b5b265b194b284725421546582b562))).map Grid.toRows)
private def box30129_7_gram49_run32 : Option (Grid 12) := box30129_7_gram49_run32Rows.map Grid.ofRows
private theorem box30129_7_gram49_run32_eq : (box30129_7_gram49_run0.bind (run row30129Orientation.signs 32 0x607360b2b0526052764250b17041723071207210321042b864b5b265b1942194b28472547063b062406260527642654250b15021312042b8b49864b5b265b194b284725421546582b562)) = box30129_7_gram49_run32 := by decide +kernel

private def box30129_7_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram49_run32.bind (run row30129Orientation.signs 5 0x607360b2b05260527642))).map Grid.toRows)
private def box30129_7_gram49_run64 : Option (Grid 12) := box30129_7_gram49_run64Rows.map Grid.ofRows
private theorem box30129_7_gram49_run64_eq : (box30129_7_gram49_run32.bind (run row30129Orientation.signs 5 0x607360b2b05260527642)) = box30129_7_gram49_run64 := by decide +kernel

private theorem box30129_7_gram49_run : box30129_7_gram48_left.bind (run row30129Orientation.signs 69 0x607360b2b0526052764250b17041723071207210321042b864b5b265b1942194b28472547063b062406260527642654250b15021312042b8b49864b5b265b194b284725421546582b562b06298426032321085ba64b842b8b498ba85b2849254215486b2b56298423120321042b8b284b254925421545491b4982194915498425491317042b871957594) = box30129_7_gram49_run64 :=
  run_from_eq row30129Orientation.signs 32 37 0x607360b2b0526052764250b17041723071207210321042b864b5b265b1942194b28472547063b062406260527642654250b15021312042b8b49864b5b265b194b284725421546582b562b06298426032321085ba64b842b8b498ba85b2849254215486b2b56298423120321042b8b284b254925421545491b4982194915498425491317042b871957594 box30129_7_gram49_run0_eq (run_from_eq row30129Orientation.signs 32 5 0x607360b2b0526052764250b17041723071207210321042b864b5b265b1942194b28472547063b062406260527642654250b15021312042b8b49864b5b265b194b284725421546582b562 box30129_7_gram49_run32_eq (box30129_7_gram49_run64_eq))

def box30129_7_gram49 : Tree 12 := .close 69 0x607360b2b0526052764250b17041723071207210321042b864b5b265b1942194b28472547063b062406260527642654250b15021312042b8b49864b5b265b194b284725421546582b562b06298426032321085ba64b842b8b498ba85b2849254215486b2b56298423120321042b8b284b254925421545491b4982194915498425491317042b871957594
private theorem box30129_7_gram49_checked : box30129_7_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram49_run (by decide +kernel)

private def box30129_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram48_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491))).map Grid.toRows)
private def box30129_7_gram50_run0 : Option (Grid 12) := box30129_7_gram50_run0Rows.map Grid.ofRows
private theorem box30129_7_gram50_run0_eq : (box30129_7_gram48_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491)) = box30129_7_gram50_run0 := by decide +kernel

private theorem box30129_7_gram50_run : box30129_7_gram48_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491) = box30129_7_gram50_run0 :=
  box30129_7_gram50_run0_eq

def box30129_7_gram50 : Tree 12 := .close 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491
private theorem box30129_7_gram50_checked : box30129_7_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram50_run (by decide +kernel)

def box30129_7_gram48 : Tree 12 := .split 6 0x9854915442b872a5b4954295 2 8 (-96117658226420) box30129_7_gram49 box30129_7_gram50
private theorem box30129_7_gram48_checked : box30129_7_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram48_run box30129_7_gram48_left_eq box30129_7_gram48_right_eq box30129_7_gram49_checked box30129_7_gram50_checked

private def box30129_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram47_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485219491544251))).map Grid.toRows)
private def box30129_7_gram51_run0 : Option (Grid 12) := box30129_7_gram51_run0Rows.map Grid.ofRows
private theorem box30129_7_gram51_run0_eq : (box30129_7_gram47_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485219491544251)) = box30129_7_gram51_run0 := by decide +kernel

private theorem box30129_7_gram51_run : box30129_7_gram47_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485219491544251) = box30129_7_gram51_run0 :=
  box30129_7_gram51_run0_eq

private def box30129_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram51_run0 0 0 2 8 (-96117658226420) false).map Grid.toRows)
private def box30129_7_gram51_left : Option (Grid 12) := box30129_7_gram51_leftRows.map Grid.ofRows
private theorem box30129_7_gram51_left_eq : splitChild? row30129Orientation.signs box30129_7_gram51_run0 0 0 2 8 (-96117658226420) false = box30129_7_gram51_left := by decide +kernel

private def box30129_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram51_run0 0 0 2 8 (-96117658226420) true).map Grid.toRows)
private def box30129_7_gram51_right : Option (Grid 12) := box30129_7_gram51_rightRows.map Grid.ofRows
private theorem box30129_7_gram51_right_eq : splitChild? row30129Orientation.signs box30129_7_gram51_run0 0 0 2 8 (-96117658226420) true = box30129_7_gram51_right := by decide +kernel

private def box30129_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram51_left.bind (run row30129Orientation.signs 6 0x42513120b294219442b89852))).map Grid.toRows)
private def box30129_7_gram52_run0 : Option (Grid 12) := box30129_7_gram52_run0Rows.map Grid.ofRows
private theorem box30129_7_gram52_run0_eq : (box30129_7_gram51_left.bind (run row30129Orientation.signs 6 0x42513120b294219442b89852)) = box30129_7_gram52_run0 := by decide +kernel

private theorem box30129_7_gram52_run : box30129_7_gram51_left.bind (run row30129Orientation.signs 6 0x42513120b294219442b89852) = box30129_7_gram52_run0 :=
  box30129_7_gram52_run0_eq

private def box30129_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram52_run0 0 0 5 8 (-111080699513691) false).map Grid.toRows)
private def box30129_7_gram52_left : Option (Grid 12) := box30129_7_gram52_leftRows.map Grid.ofRows
private theorem box30129_7_gram52_left_eq : splitChild? row30129Orientation.signs box30129_7_gram52_run0 0 0 5 8 (-111080699513691) false = box30129_7_gram52_left := by decide +kernel

private def box30129_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram52_run0 0 0 5 8 (-111080699513691) true).map Grid.toRows)
private def box30129_7_gram52_right : Option (Grid 12) := box30129_7_gram52_rightRows.map Grid.ofRows
private theorem box30129_7_gram52_right_eq : splitChild? row30129Orientation.signs box30129_7_gram52_run0 0 0 5 8 (-111080699513691) true = box30129_7_gram52_right := by decide +kernel

private def box30129_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram52_left.bind (run row30129Orientation.signs 32 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265b2847654b1a2b0624062b0526052654250b1645142b864b5a2b561b5b2a5a285b284b1a26582b0626152b052654260323120321085ba61ba64b842b8a6b564b5a2b5a1b5b2a5ba85a285b28486b265b2a052614250213120321085ba42b8b2a5ba85a285b1942194b28485ba64b842b8b5a8759886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_7_gram53_run0 : Option (Grid 12) := box30129_7_gram53_run0Rows.map Grid.ofRows
private theorem box30129_7_gram53_run0_eq : (box30129_7_gram52_left.bind (run row30129Orientation.signs 32 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265b2847654b1a2b0624062b0526052654250b1645142b864b5a2b561b5b2a5a285b284b1a26582b0626152b052654260323120321085ba61ba64b842b8a6b564b5a2b5a1b5b2a5ba85a285b28486b265b2a052614250213120321085ba42b8b2a5ba85a285b1942194b28485ba64b842b8b5a8759886b5b2a5ba85b485a285b185)) = box30129_7_gram53_run0 := by decide +kernel

private def box30129_7_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram53_run0.bind (run row30129Orientation.signs 32 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265b2847654b1a2b0624062b0526052654250b1645142b864b5a2b561b5b2a5a285b284b1a26582b0626152b052654260323120321085ba61ba64b842b8a6b564b5))).map Grid.toRows)
private def box30129_7_gram53_run32 : Option (Grid 12) := box30129_7_gram53_run32Rows.map Grid.ofRows
private theorem box30129_7_gram53_run32_eq : (box30129_7_gram53_run0.bind (run row30129Orientation.signs 32 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265b2847654b1a2b0624062b0526052654250b1645142b864b5a2b561b5b2a5a285b284b1a26582b0626152b052654260323120321085ba61ba64b842b8a6b564b5)) = box30129_7_gram53_run32 := by decide +kernel

private def box30129_7_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram53_run32.bind (run row30129Orientation.signs 32 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265))).map Grid.toRows)
private def box30129_7_gram53_run64 : Option (Grid 12) := box30129_7_gram53_run64Rows.map Grid.ofRows
private theorem box30129_7_gram53_run64_eq : (box30129_7_gram53_run32.bind (run row30129Orientation.signs 32 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265)) = box30129_7_gram53_run64 := by decide +kernel

private def box30129_7_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram53_run64.bind (run row30129Orientation.signs 12 0x5064607340527642504265b150b154616451704171a07230))).map Grid.toRows)
private def box30129_7_gram53_run96 : Option (Grid 12) := box30129_7_gram53_run96Rows.map Grid.ofRows
private theorem box30129_7_gram53_run96_eq : (box30129_7_gram53_run64.bind (run row30129Orientation.signs 12 0x5064607340527642504265b150b154616451704171a07230)) = box30129_7_gram53_run96 := by decide +kernel

private theorem box30129_7_gram53_run : box30129_7_gram52_left.bind (run row30129Orientation.signs 108 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265b2847654b1a2b0624062b0526052654250b1645142b864b5a2b561b5b2a5a285b284b1a26582b0626152b052654260323120321085ba61ba64b842b8a6b564b5a2b5a1b5b2a5ba85a285b28486b265b2a052614250213120321085ba42b8b2a5ba85a285b1942194b28485ba64b842b8b5a8759886b5b2a5ba85b485a285b185) = box30129_7_gram53_run96 :=
  run_from_eq row30129Orientation.signs 32 76 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265b2847654b1a2b0624062b0526052654250b1645142b864b5a2b561b5b2a5a285b284b1a26582b0626152b052654260323120321085ba61ba64b842b8a6b564b5a2b5a1b5b2a5ba85a285b28486b265b2a052614250213120321085ba42b8b2a5ba85a285b1942194b28485ba64b842b8b5a8759886b5b2a5ba85b485a285b185 box30129_7_gram53_run0_eq (run_from_eq row30129Orientation.signs 32 44 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265b2847654b1a2b0624062b0526052654250b1645142b864b5a2b561b5b2a5a285b284b1a26582b0626152b052654260323120321085ba61ba64b842b8a6b564b5 box30129_7_gram53_run32_eq (run_from_eq row30129Orientation.signs 32 12 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265 box30129_7_gram53_run64_eq (box30129_7_gram53_run96_eq)))

def box30129_7_gram53 : Tree 12 := .close 108 0x5064607340527642504265b150b154616451704171a072306120321064b561b5a0b560b572a571957564b0547063b1a2b06240626052405276426542504250b16451723061203120321042b864b5a2b560b572a5ba85b265b2847654b1a2b0624062b0526052654250b1645142b864b5a2b561b5b2a5a285b284b1a26582b0626152b052654260323120321085ba61ba64b842b8a6b564b5a2b5a1b5b2a5ba85a285b28486b265b2a052614250213120321085ba42b8b2a5ba85a285b1942194b28485ba64b842b8b5a8759886b5b2a5ba85b485a285b185
private theorem box30129_7_gram53_checked : box30129_7_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram53_run (by decide +kernel)

private def box30129_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram52_right.bind (run row30129Orientation.signs 12 0xb29431203210b4982194984242b8b2a572a5a285b1856582))).map Grid.toRows)
private def box30129_7_gram54_run0 : Option (Grid 12) := box30129_7_gram54_run0Rows.map Grid.ofRows
private theorem box30129_7_gram54_run0_eq : (box30129_7_gram52_right.bind (run row30129Orientation.signs 12 0xb29431203210b4982194984242b8b2a572a5a285b1856582)) = box30129_7_gram54_run0 := by decide +kernel

private theorem box30129_7_gram54_run : box30129_7_gram52_right.bind (run row30129Orientation.signs 12 0xb29431203210b4982194984242b8b2a572a5a285b1856582) = box30129_7_gram54_run0 :=
  box30129_7_gram54_run0_eq

private def box30129_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram54_run0 0 0 4 5 (93488898500248) false).map Grid.toRows)
private def box30129_7_gram54_left : Option (Grid 12) := box30129_7_gram54_leftRows.map Grid.ofRows
private theorem box30129_7_gram54_left_eq : splitChild? row30129Orientation.signs box30129_7_gram54_run0 0 0 4 5 (93488898500248) false = box30129_7_gram54_left := by decide +kernel

private def box30129_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram54_run0 0 0 4 5 (93488898500248) true).map Grid.toRows)
private def box30129_7_gram54_right : Option (Grid 12) := box30129_7_gram54_rightRows.map Grid.ofRows
private theorem box30129_7_gram54_right_eq : splitChild? row30129Orientation.signs box30129_7_gram54_run0 0 0 4 5 (93488898500248) true = box30129_7_gram54_right := by decide +kernel

private def box30129_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram54_left.bind (run row30129Orientation.signs 32 0x607360b2b05276426451704150416450723071206120725460547063406260524052764250b17230321061ba42b8a6b564b5b265b194b28472547063b1a26582b482b562b062b05276426142603250213120321042b864b5a2b5ba85b265b28486b26582b5623120321064b842b8b498b2847254215486b298423120321042b8b28471957594b294915421544251))).map Grid.toRows)
private def box30129_7_gram55_run0 : Option (Grid 12) := box30129_7_gram55_run0Rows.map Grid.ofRows
private theorem box30129_7_gram55_run0_eq : (box30129_7_gram54_left.bind (run row30129Orientation.signs 32 0x607360b2b05276426451704150416450723071206120725460547063406260524052764250b17230321061ba42b8a6b564b5b265b194b28472547063b1a26582b482b562b062b05276426142603250213120321042b864b5a2b5ba85b265b28486b26582b5623120321064b842b8b498b2847254215486b298423120321042b8b28471957594b294915421544251)) = box30129_7_gram55_run0 := by decide +kernel

private def box30129_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram55_run0.bind (run row30129Orientation.signs 32 0x607360b2b05276426451704150416450723071206120725460547063406260524052764250b17230321061ba42b8a6b564b5b265b194b28472547063b1a26582b482b562b062b052764261426032))).map Grid.toRows)
private def box30129_7_gram55_run32 : Option (Grid 12) := box30129_7_gram55_run32Rows.map Grid.ofRows
private theorem box30129_7_gram55_run32_eq : (box30129_7_gram55_run0.bind (run row30129Orientation.signs 32 0x607360b2b05276426451704150416450723071206120725460547063406260524052764250b17230321061ba42b8a6b564b5b265b194b28472547063b1a26582b482b562b062b052764261426032)) = box30129_7_gram55_run32 := by decide +kernel

private def box30129_7_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram55_run32.bind (run row30129Orientation.signs 7 0x607360b2b0527642645170415041))).map Grid.toRows)
private def box30129_7_gram55_run64 : Option (Grid 12) := box30129_7_gram55_run64Rows.map Grid.ofRows
private theorem box30129_7_gram55_run64_eq : (box30129_7_gram55_run32.bind (run row30129Orientation.signs 7 0x607360b2b0527642645170415041)) = box30129_7_gram55_run64 := by decide +kernel

private theorem box30129_7_gram55_run : box30129_7_gram54_left.bind (run row30129Orientation.signs 71 0x607360b2b05276426451704150416450723071206120725460547063406260524052764250b17230321061ba42b8a6b564b5b265b194b28472547063b1a26582b482b562b062b05276426142603250213120321042b864b5a2b5ba85b265b28486b26582b5623120321064b842b8b498b2847254215486b298423120321042b8b28471957594b294915421544251) = box30129_7_gram55_run64 :=
  run_from_eq row30129Orientation.signs 32 39 0x607360b2b05276426451704150416450723071206120725460547063406260524052764250b17230321061ba42b8a6b564b5b265b194b28472547063b1a26582b482b562b062b05276426142603250213120321042b864b5a2b5ba85b265b28486b26582b5623120321064b842b8b498b2847254215486b298423120321042b8b28471957594b294915421544251 box30129_7_gram55_run0_eq (run_from_eq row30129Orientation.signs 32 7 0x607360b2b05276426451704150416450723071206120725460547063406260524052764250b17230321061ba42b8a6b564b5b265b194b28472547063b1a26582b482b562b062b052764261426032 box30129_7_gram55_run32_eq (box30129_7_gram55_run64_eq))

def box30129_7_gram55 : Tree 12 := .close 71 0x607360b2b05276426451704150416450723071206120725460547063406260524052764250b17230321061ba42b8a6b564b5b265b194b28472547063b1a26582b482b562b062b05276426142603250213120321042b864b5a2b5ba85b265b28486b26582b5623120321064b842b8b498b2847254215486b298423120321042b8b28471957594b294915421544251
private theorem box30129_7_gram55_checked : box30129_7_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram55_run (by decide +kernel)

private def box30129_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram54_right.bind (run row30129Orientation.signs 32 0x65b1b5616541612061baa6b564b560b5ba85a685b19486b26582b562b062b05261425042603250b1321064b8b498a6b5ba85b1942194b28486b2b562b062b0529842603250213120321042b8b4982194b284915498424251))).map Grid.toRows)
private def box30129_7_gram56_run0 : Option (Grid 12) := box30129_7_gram56_run0Rows.map Grid.ofRows
private theorem box30129_7_gram56_run0_eq : (box30129_7_gram54_right.bind (run row30129Orientation.signs 32 0x65b1b5616541612061baa6b564b560b5ba85a685b19486b26582b562b062b05261425042603250b1321064b8b498a6b5ba85b1942194b28486b2b562b062b0529842603250213120321042b8b4982194b284915498424251)) = box30129_7_gram56_run0 := by decide +kernel

private def box30129_7_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram56_run0.bind (run row30129Orientation.signs 12 0x65b1b5616541612061baa6b564b560b5ba85a685b19486b2))).map Grid.toRows)
private def box30129_7_gram56_run32 : Option (Grid 12) := box30129_7_gram56_run32Rows.map Grid.ofRows
private theorem box30129_7_gram56_run32_eq : (box30129_7_gram56_run0.bind (run row30129Orientation.signs 12 0x65b1b5616541612061baa6b564b560b5ba85a685b19486b2)) = box30129_7_gram56_run32 := by decide +kernel

private theorem box30129_7_gram56_run : box30129_7_gram54_right.bind (run row30129Orientation.signs 44 0x65b1b5616541612061baa6b564b560b5ba85a685b19486b26582b562b062b05261425042603250b1321064b8b498a6b5ba85b1942194b28486b2b562b062b0529842603250213120321042b8b4982194b284915498424251) = box30129_7_gram56_run32 :=
  run_from_eq row30129Orientation.signs 32 12 0x65b1b5616541612061baa6b564b560b5ba85a685b19486b26582b562b062b05261425042603250b1321064b8b498a6b5ba85b1942194b28486b2b562b062b0529842603250213120321042b8b4982194b284915498424251 box30129_7_gram56_run0_eq (box30129_7_gram56_run32_eq)

def box30129_7_gram56 : Tree 12 := .close 44 0x65b1b5616541612061baa6b564b560b5ba85a685b19486b26582b562b062b05261425042603250b1321064b8b498a6b5ba85b1942194b28486b2b562b062b0529842603250213120321042b8b4982194b284915498424251
private theorem box30129_7_gram56_checked : box30129_7_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram56_run (by decide +kernel)

def box30129_7_gram54 : Tree 12 := .split 12 0xb29431203210b4982194984242b8b2a572a5a285b1856582 4 5 (93488898500248) box30129_7_gram55 box30129_7_gram56
private theorem box30129_7_gram54_checked : box30129_7_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram54_run box30129_7_gram54_left_eq box30129_7_gram54_right_eq box30129_7_gram55_checked box30129_7_gram56_checked

def box30129_7_gram52 : Tree 12 := .split 6 0x42513120b294219442b89852 5 8 (-111080699513691) box30129_7_gram53 box30129_7_gram54
private theorem box30129_7_gram52_checked : box30129_7_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram52_run box30129_7_gram52_left_eq box30129_7_gram52_right_eq box30129_7_gram53_checked box30129_7_gram54_checked

private def box30129_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram51_right.bind (run row30129Orientation.signs 21 0x426565b465826482b56264b842b8b49882b5b28486b285b29842425142b882b52194b28442b8b2a5a285))).map Grid.toRows)
private def box30129_7_gram57_run0 : Option (Grid 12) := box30129_7_gram57_run0Rows.map Grid.ofRows
private theorem box30129_7_gram57_run0_eq : (box30129_7_gram51_right.bind (run row30129Orientation.signs 21 0x426565b465826482b56264b842b8b49882b5b28486b285b29842425142b882b52194b28442b8b2a5a285)) = box30129_7_gram57_run0 := by decide +kernel

private theorem box30129_7_gram57_run : box30129_7_gram51_right.bind (run row30129Orientation.signs 21 0x426565b465826482b56264b842b8b49882b5b28486b285b29842425142b882b52194b28442b8b2a5a285) = box30129_7_gram57_run0 :=
  box30129_7_gram57_run0_eq

def box30129_7_gram57 : Tree 12 := .close 21 0x426565b465826482b56264b842b8b49882b5b28486b285b29842425142b882b52194b28442b8b2a5a285
private theorem box30129_7_gram57_checked : box30129_7_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram57_run (by decide +kernel)

def box30129_7_gram51 : Tree 12 := .split 8 0x42512194425142b8b485219491544251 2 8 (-96117658226420) box30129_7_gram52 box30129_7_gram57
private theorem box30129_7_gram51_checked : box30129_7_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram51_run box30129_7_gram51_left_eq box30129_7_gram51_right_eq box30129_7_gram52_checked box30129_7_gram57_checked

def box30129_7_gram47 : Tree 12 := .split 11 0x85ba42b8b2a5ba85a28585baba8585ba86b5ba85b485 4 5 (70838004121503) box30129_7_gram48 box30129_7_gram51
private theorem box30129_7_gram47_checked : box30129_7_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram47_run box30129_7_gram47_left_eq box30129_7_gram47_right_eq box30129_7_gram48_checked box30129_7_gram51_checked

private theorem box30129_7_gram58_run : box30129_7_gram46_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram46_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram46_right

private def box30129_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram46_right 0 0 4 5 (70838004121503) false).map Grid.toRows)
private def box30129_7_gram58_left : Option (Grid 12) := box30129_7_gram58_leftRows.map Grid.ofRows
private theorem box30129_7_gram58_left_eq : splitChild? row30129Orientation.signs box30129_7_gram46_right 0 0 4 5 (70838004121503) false = box30129_7_gram58_left := by decide +kernel

private def box30129_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram46_right 0 0 4 5 (70838004121503) true).map Grid.toRows)
private def box30129_7_gram58_right : Option (Grid 12) := box30129_7_gram58_rightRows.map Grid.ofRows
private theorem box30129_7_gram58_right_eq : splitChild? row30129Orientation.signs box30129_7_gram46_right 0 0 4 5 (70838004121503) true = box30129_7_gram58_right := by decide +kernel

private def box30129_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram58_left.bind (run row30129Orientation.signs 17 0x8754854287b974b954b842b8b48798b4b7548754b25454b942b8b4954295b4857594))).map Grid.toRows)
private def box30129_7_gram59_run0 : Option (Grid 12) := box30129_7_gram59_run0Rows.map Grid.ofRows
private theorem box30129_7_gram59_run0_eq : (box30129_7_gram58_left.bind (run row30129Orientation.signs 17 0x8754854287b974b954b842b8b48798b4b7548754b25454b942b8b4954295b4857594)) = box30129_7_gram59_run0 := by decide +kernel

private theorem box30129_7_gram59_run : box30129_7_gram58_left.bind (run row30129Orientation.signs 17 0x8754854287b974b954b842b8b48798b4b7548754b25454b942b8b4954295b4857594) = box30129_7_gram59_run0 :=
  box30129_7_gram59_run0_eq

def box30129_7_gram59 : Tree 12 := .close 17 0x8754854287b974b954b842b8b48798b4b7548754b25454b942b8b4954295b4857594
private theorem box30129_7_gram59_checked : box30129_7_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram59_run (by decide +kernel)

private def box30129_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram58_right.bind (run row30129Orientation.signs 3 0xb49581a49154))).map Grid.toRows)
private def box30129_7_gram60_run0 : Option (Grid 12) := box30129_7_gram60_run0Rows.map Grid.ofRows
private theorem box30129_7_gram60_run0_eq : (box30129_7_gram58_right.bind (run row30129Orientation.signs 3 0xb49581a49154)) = box30129_7_gram60_run0 := by decide +kernel

private theorem box30129_7_gram60_run : box30129_7_gram58_right.bind (run row30129Orientation.signs 3 0xb49581a49154) = box30129_7_gram60_run0 :=
  box30129_7_gram60_run0_eq

private def box30129_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram60_run0 0 0 2 8 (-96117658226420) false).map Grid.toRows)
private def box30129_7_gram60_left : Option (Grid 12) := box30129_7_gram60_leftRows.map Grid.ofRows
private theorem box30129_7_gram60_left_eq : splitChild? row30129Orientation.signs box30129_7_gram60_run0 0 0 2 8 (-96117658226420) false = box30129_7_gram60_left := by decide +kernel

private def box30129_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram60_run0 0 0 2 8 (-96117658226420) true).map Grid.toRows)
private def box30129_7_gram60_right : Option (Grid 12) := box30129_7_gram60_rightRows.map Grid.ofRows
private theorem box30129_7_gram60_right_eq : splitChild? row30129Orientation.signs box30129_7_gram60_run0 0 0 2 8 (-96117658226420) true = box30129_7_gram60_right := by decide +kernel

private def box30129_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram60_left.bind (run row30129Orientation.signs 10 0x658242b886b5658286b5b265658286b565828652))).map Grid.toRows)
private def box30129_7_gram61_run0 : Option (Grid 12) := box30129_7_gram61_run0Rows.map Grid.ofRows
private theorem box30129_7_gram61_run0_eq : (box30129_7_gram60_left.bind (run row30129Orientation.signs 10 0x658242b886b5658286b5b265658286b565828652)) = box30129_7_gram61_run0 := by decide +kernel

private theorem box30129_7_gram61_run : box30129_7_gram60_left.bind (run row30129Orientation.signs 10 0x658242b886b5658286b5b265658286b565828652) = box30129_7_gram61_run0 :=
  box30129_7_gram61_run0_eq

private def box30129_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram61_run0 0 0 5 8 (-52038327616834) false).map Grid.toRows)
private def box30129_7_gram61_left : Option (Grid 12) := box30129_7_gram61_leftRows.map Grid.ofRows
private theorem box30129_7_gram61_left_eq : splitChild? row30129Orientation.signs box30129_7_gram61_run0 0 0 5 8 (-52038327616834) false = box30129_7_gram61_left := by decide +kernel

private def box30129_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram61_run0 0 0 5 8 (-52038327616834) true).map Grid.toRows)
private def box30129_7_gram61_right : Option (Grid 12) := box30129_7_gram61_rightRows.map Grid.ofRows
private theorem box30129_7_gram61_right_eq : splitChild? row30129Orientation.signs box30129_7_gram61_run0 0 0 5 8 (-52038327616834) true = box30129_7_gram61_right := by decide +kernel

private def box30129_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram61_left.bind (run row30129Orientation.signs 13 0xb2652194658264b842b886b5b2656582425186b5b485b2856582))).map Grid.toRows)
private def box30129_7_gram62_run0 : Option (Grid 12) := box30129_7_gram62_run0Rows.map Grid.ofRows
private theorem box30129_7_gram62_run0_eq : (box30129_7_gram61_left.bind (run row30129Orientation.signs 13 0xb2652194658264b842b886b5b2656582425186b5b485b2856582)) = box30129_7_gram62_run0 := by decide +kernel

private theorem box30129_7_gram62_run : box30129_7_gram61_left.bind (run row30129Orientation.signs 13 0xb2652194658264b842b886b5b2656582425186b5b485b2856582) = box30129_7_gram62_run0 :=
  box30129_7_gram62_run0_eq

private def box30129_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram62_run0 0 0 4 5 (93488898500248) false).map Grid.toRows)
private def box30129_7_gram62_left : Option (Grid 12) := box30129_7_gram62_leftRows.map Grid.ofRows
private theorem box30129_7_gram62_left_eq : splitChild? row30129Orientation.signs box30129_7_gram62_run0 0 0 4 5 (93488898500248) false = box30129_7_gram62_left := by decide +kernel

private def box30129_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram62_run0 0 0 4 5 (93488898500248) true).map Grid.toRows)
private def box30129_7_gram62_right : Option (Grid 12) := box30129_7_gram62_rightRows.map Grid.ofRows
private theorem box30129_7_gram62_right_eq : splitChild? row30129Orientation.signs box30129_7_gram62_run0 0 0 4 5 (93488898500248) true = box30129_7_gram62_right := by decide +kernel

private def box30129_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram62_left.bind (run row30129Orientation.signs 4 0x8542428582544251))).map Grid.toRows)
private def box30129_7_gram63_run0 : Option (Grid 12) := box30129_7_gram63_run0Rows.map Grid.ofRows
private theorem box30129_7_gram63_run0_eq : (box30129_7_gram62_left.bind (run row30129Orientation.signs 4 0x8542428582544251)) = box30129_7_gram63_run0 := by decide +kernel

private theorem box30129_7_gram63_run : box30129_7_gram62_left.bind (run row30129Orientation.signs 4 0x8542428582544251) = box30129_7_gram63_run0 :=
  box30129_7_gram63_run0_eq

def box30129_7_gram63 : Tree 12 := .close 4 0x8542428582544251
private theorem box30129_7_gram63_checked : box30129_7_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram63_run (by decide +kernel)

private def box30129_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram62_right.bind (run row30129Orientation.signs 27 0x40624052504142b864b5b2846054406260524051504164b842b8b498406260529842502142b864b5b485219498549154645250424251))).map Grid.toRows)
private def box30129_7_gram64_run0 : Option (Grid 12) := box30129_7_gram64_run0Rows.map Grid.ofRows
private theorem box30129_7_gram64_run0_eq : (box30129_7_gram62_right.bind (run row30129Orientation.signs 27 0x40624052504142b864b5b2846054406260524051504164b842b8b498406260529842502142b864b5b485219498549154645250424251)) = box30129_7_gram64_run0 := by decide +kernel

private theorem box30129_7_gram64_run : box30129_7_gram62_right.bind (run row30129Orientation.signs 27 0x40624052504142b864b5b2846054406260524051504164b842b8b498406260529842502142b864b5b485219498549154645250424251) = box30129_7_gram64_run0 :=
  box30129_7_gram64_run0_eq

def box30129_7_gram64 : Tree 12 := .close 27 0x40624052504142b864b5b2846054406260524051504164b842b8b498406260529842502142b864b5b485219498549154645250424251
private theorem box30129_7_gram64_checked : box30129_7_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram64_run (by decide +kernel)

def box30129_7_gram62 : Tree 12 := .split 13 0xb2652194658264b842b886b5b2656582425186b5b485b2856582 4 5 (93488898500248) box30129_7_gram63 box30129_7_gram64
private theorem box30129_7_gram62_checked : box30129_7_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram62_run box30129_7_gram62_left_eq box30129_7_gram62_right_eq box30129_7_gram63_checked box30129_7_gram64_checked

private def box30129_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram61_right.bind (run row30129Orientation.signs 28 0x8165819491849154658254828152615285426142425186b5428598b4219465828562425164b842b8b28686b5b485b2852194658286524251))).map Grid.toRows)
private def box30129_7_gram65_run0 : Option (Grid 12) := box30129_7_gram65_run0Rows.map Grid.ofRows
private theorem box30129_7_gram65_run0_eq : (box30129_7_gram61_right.bind (run row30129Orientation.signs 28 0x8165819491849154658254828152615285426142425186b5428598b4219465828562425164b842b8b28686b5b485b2852194658286524251)) = box30129_7_gram65_run0 := by decide +kernel

private theorem box30129_7_gram65_run : box30129_7_gram61_right.bind (run row30129Orientation.signs 28 0x8165819491849154658254828152615285426142425186b5428598b4219465828562425164b842b8b28686b5b485b2852194658286524251) = box30129_7_gram65_run0 :=
  box30129_7_gram65_run0_eq

def box30129_7_gram65 : Tree 12 := .close 28 0x8165819491849154658254828152615285426142425186b5428598b4219465828562425164b842b8b28686b5b485b2852194658286524251
private theorem box30129_7_gram65_checked : box30129_7_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram65_run (by decide +kernel)

def box30129_7_gram61 : Tree 12 := .split 10 0x658242b886b5658286b5b265658286b565828652 5 8 (-52038327616834) box30129_7_gram62 box30129_7_gram65
private theorem box30129_7_gram61_checked : box30129_7_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram61_run box30129_7_gram61_left_eq box30129_7_gram61_right_eq box30129_7_gram62_checked box30129_7_gram65_checked

private def box30129_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram60_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b2656582))).map Grid.toRows)
private def box30129_7_gram66_run0 : Option (Grid 12) := box30129_7_gram66_run0Rows.map Grid.ofRows
private theorem box30129_7_gram66_run0_eq : (box30129_7_gram60_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b2656582)) = box30129_7_gram66_run0 := by decide +kernel

private theorem box30129_7_gram66_run : box30129_7_gram60_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b2656582) = box30129_7_gram66_run0 :=
  box30129_7_gram66_run0_eq

private def box30129_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram66_run0 0 0 5 8 (-52038327616834) false).map Grid.toRows)
private def box30129_7_gram66_left : Option (Grid 12) := box30129_7_gram66_leftRows.map Grid.ofRows
private theorem box30129_7_gram66_left_eq : splitChild? row30129Orientation.signs box30129_7_gram66_run0 0 0 5 8 (-52038327616834) false = box30129_7_gram66_left := by decide +kernel

private def box30129_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram66_run0 0 0 5 8 (-52038327616834) true).map Grid.toRows)
private def box30129_7_gram66_right : Option (Grid 12) := box30129_7_gram66_rightRows.map Grid.ofRows
private theorem box30129_7_gram66_right_eq : splitChild? row30129Orientation.signs box30129_7_gram66_run0 0 0 5 8 (-52038327616834) true = box30129_7_gram66_right := by decide +kernel

private def box30129_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram66_left.bind (run row30129Orientation.signs 20 0x42b882b5b265b2846582425154b8b49886b2b5629842b284425142b8b4982194984242b8b2859852))).map Grid.toRows)
private def box30129_7_gram67_run0 : Option (Grid 12) := box30129_7_gram67_run0Rows.map Grid.ofRows
private theorem box30129_7_gram67_run0_eq : (box30129_7_gram66_left.bind (run row30129Orientation.signs 20 0x42b882b5b265b2846582425154b8b49886b2b5629842b284425142b8b4982194984242b8b2859852)) = box30129_7_gram67_run0 := by decide +kernel

private theorem box30129_7_gram67_run : box30129_7_gram66_left.bind (run row30129Orientation.signs 20 0x42b882b5b265b2846582425154b8b49886b2b5629842b284425142b8b4982194984242b8b2859852) = box30129_7_gram67_run0 :=
  box30129_7_gram67_run0_eq

def box30129_7_gram67 : Tree 12 := .close 20 0x42b882b5b265b2846582425154b8b49886b2b5629842b284425142b8b4982194984242b8b2859852
private theorem box30129_7_gram67_checked : box30129_7_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram66_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram67_run (by decide +kernel)

private def box30129_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram66_right.bind (run row30129Orientation.signs 7 0xb9849842984142b8b485b2858152))).map Grid.toRows)
private def box30129_7_gram68_run0 : Option (Grid 12) := box30129_7_gram68_run0Rows.map Grid.ofRows
private theorem box30129_7_gram68_run0_eq : (box30129_7_gram66_right.bind (run row30129Orientation.signs 7 0xb9849842984142b8b485b2858152)) = box30129_7_gram68_run0 := by decide +kernel

private theorem box30129_7_gram68_run : box30129_7_gram66_right.bind (run row30129Orientation.signs 7 0xb9849842984142b8b485b2858152) = box30129_7_gram68_run0 :=
  box30129_7_gram68_run0_eq

def box30129_7_gram68 : Tree 12 := .close 7 0xb9849842984142b8b485b2858152
private theorem box30129_7_gram68_checked : box30129_7_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram66_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram68_run (by decide +kernel)

def box30129_7_gram66 : Tree 12 := .split 6 0x42512194425142b8b2656582 5 8 (-52038327616834) box30129_7_gram67 box30129_7_gram68
private theorem box30129_7_gram66_checked : box30129_7_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram66_run box30129_7_gram66_left_eq box30129_7_gram66_right_eq box30129_7_gram67_checked box30129_7_gram68_checked

def box30129_7_gram60 : Tree 12 := .split 3 0xb49581a49154 2 8 (-96117658226420) box30129_7_gram61 box30129_7_gram66
private theorem box30129_7_gram60_checked : box30129_7_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram60_run box30129_7_gram60_left_eq box30129_7_gram60_right_eq box30129_7_gram61_checked box30129_7_gram66_checked

def box30129_7_gram58 : Tree 12 := .split 0 0x0 4 5 (70838004121503) box30129_7_gram59 box30129_7_gram60
private theorem box30129_7_gram58_checked : box30129_7_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram58_run box30129_7_gram58_left_eq box30129_7_gram58_right_eq box30129_7_gram59_checked box30129_7_gram60_checked

def box30129_7_gram46 : Tree 12 := .split 0 0x0 5 8 (-82930053760888) box30129_7_gram47 box30129_7_gram58
theorem box30129_7_gram46_checked : box30129_7_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram46_run box30129_7_gram46_left_eq box30129_7_gram46_right_eq box30129_7_gram47_checked box30129_7_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
