module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

/-! # Gram checks for row 30129 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_6_gram44_run : box30129_6_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram2_right

private def box30129_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram2_right 0 0 5 8 (-82294194938272) false).map Grid.toRows)
private def box30129_6_gram44_left : Option (Grid 12) := box30129_6_gram44_leftRows.map Grid.ofRows
private theorem box30129_6_gram44_left_eq : splitChild? row30129Orientation.signs box30129_6_gram2_right 0 0 5 8 (-82294194938272) false = box30129_6_gram44_left := by decide +kernel

private def box30129_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram2_right 0 0 5 8 (-82294194938272) true).map Grid.toRows)
private def box30129_6_gram44_right : Option (Grid 12) := box30129_6_gram44_rightRows.map Grid.ofRows
private theorem box30129_6_gram44_right_eq : splitChild? row30129Orientation.signs box30129_6_gram2_right 0 0 5 8 (-82294194938272) true = box30129_6_gram44_right := by decide +kernel

private def box30129_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram44_left.bind (run row30129Orientation.signs 9 0x85bab2a5ba85a28585ba21a5ba85a28586b5))).map Grid.toRows)
private def box30129_6_gram45_run0 : Option (Grid 12) := box30129_6_gram45_run0Rows.map Grid.ofRows
private theorem box30129_6_gram45_run0_eq : (box30129_6_gram44_left.bind (run row30129Orientation.signs 9 0x85bab2a5ba85a28585ba21a5ba85a28586b5)) = box30129_6_gram45_run0 := by decide +kernel

private theorem box30129_6_gram45_run : box30129_6_gram44_left.bind (run row30129Orientation.signs 9 0x85bab2a5ba85a28585ba21a5ba85a28586b5) = box30129_6_gram45_run0 :=
  box30129_6_gram45_run0_eq

private def box30129_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram45_run0 0 0 4 5 (69984104083915) false).map Grid.toRows)
private def box30129_6_gram45_left : Option (Grid 12) := box30129_6_gram45_leftRows.map Grid.ofRows
private theorem box30129_6_gram45_left_eq : splitChild? row30129Orientation.signs box30129_6_gram45_run0 0 0 4 5 (69984104083915) false = box30129_6_gram45_left := by decide +kernel

private def box30129_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram45_run0 0 0 4 5 (69984104083915) true).map Grid.toRows)
private def box30129_6_gram45_right : Option (Grid 12) := box30129_6_gram45_rightRows.map Grid.ofRows
private theorem box30129_6_gram45_right_eq : splitChild? row30129Orientation.signs box30129_6_gram45_run0 0 0 4 5 (69984104083915) true = box30129_6_gram45_right := by decide +kernel

private def box30129_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram45_left.bind (run row30129Orientation.signs 16 0x42b8b25491545491b49891549842549198549154549142b872a5b49542959154))).map Grid.toRows)
private def box30129_6_gram46_run0 : Option (Grid 12) := box30129_6_gram46_run0Rows.map Grid.ofRows
private theorem box30129_6_gram46_run0_eq : (box30129_6_gram45_left.bind (run row30129Orientation.signs 16 0x42b8b25491545491b49891549842549198549154549142b872a5b49542959154)) = box30129_6_gram46_run0 := by decide +kernel

private theorem box30129_6_gram46_run : box30129_6_gram45_left.bind (run row30129Orientation.signs 16 0x42b8b25491545491b49891549842549198549154549142b872a5b49542959154) = box30129_6_gram46_run0 :=
  box30129_6_gram46_run0_eq

private def box30129_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram46_run0 0 0 2 8 (-94628343114333) false).map Grid.toRows)
private def box30129_6_gram46_left : Option (Grid 12) := box30129_6_gram46_leftRows.map Grid.ofRows
private theorem box30129_6_gram46_left_eq : splitChild? row30129Orientation.signs box30129_6_gram46_run0 0 0 2 8 (-94628343114333) false = box30129_6_gram46_left := by decide +kernel

private def box30129_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram46_run0 0 0 2 8 (-94628343114333) true).map Grid.toRows)
private def box30129_6_gram46_right : Option (Grid 12) := box30129_6_gram46_rightRows.map Grid.ofRows
private theorem box30129_6_gram46_right_eq : splitChild? row30129Orientation.signs box30129_6_gram46_run0 0 0 2 8 (-94628343114333) true = box30129_6_gram46_right := by decide +kernel

private def box30129_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram46_left.bind (run row30129Orientation.signs 32 0x604240717120721042b864b5b26572a42194b284a254925460547063b482a482b562406260527642654250b1502142b8a4b564b5a2b5ba85b265b194b284a25472546582a482b562b0626032321085ba64b842b8b498b2a5ba85b284a254215486b2a482b5629842549131203210a4b842b8b498a2b52194b284b254925491549842549142b8b49871957594915498425491))).map Grid.toRows)
private def box30129_6_gram47_run0 : Option (Grid 12) := box30129_6_gram47_run0Rows.map Grid.ofRows
private theorem box30129_6_gram47_run0_eq : (box30129_6_gram46_left.bind (run row30129Orientation.signs 32 0x604240717120721042b864b5b26572a42194b284a254925460547063b482a482b562406260527642654250b1502142b8a4b564b5a2b5ba85b265b194b284a25472546582a482b562b0626032321085ba64b842b8b498b2a5ba85b284a254215486b2a482b5629842549131203210a4b842b8b498a2b52194b284b254925491549842549142b8b49871957594915498425491)) = box30129_6_gram47_run0 := by decide +kernel

private def box30129_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram47_run0.bind (run row30129Orientation.signs 32 0x604240717120721042b864b5b26572a42194b284a254925460547063b482a482b562406260527642654250b1502142b8a4b564b5a2b5ba85b265b194b284a25472546582a482b562b0626032321085ba64b8))).map Grid.toRows)
private def box30129_6_gram47_run32 : Option (Grid 12) := box30129_6_gram47_run32Rows.map Grid.ofRows
private theorem box30129_6_gram47_run32_eq : (box30129_6_gram47_run0.bind (run row30129Orientation.signs 32 0x604240717120721042b864b5b26572a42194b284a254925460547063b482a482b562406260527642654250b1502142b8a4b564b5a2b5ba85b265b194b284a25472546582a482b562b0626032321085ba64b8)) = box30129_6_gram47_run32 := by decide +kernel

private def box30129_6_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram47_run32.bind (run row30129Orientation.signs 9 0x604240717120721042b864b5b26572a42194))).map Grid.toRows)
private def box30129_6_gram47_run64 : Option (Grid 12) := box30129_6_gram47_run64Rows.map Grid.ofRows
private theorem box30129_6_gram47_run64_eq : (box30129_6_gram47_run32.bind (run row30129Orientation.signs 9 0x604240717120721042b864b5b26572a42194)) = box30129_6_gram47_run64 := by decide +kernel

private theorem box30129_6_gram47_run : box30129_6_gram46_left.bind (run row30129Orientation.signs 73 0x604240717120721042b864b5b26572a42194b284a254925460547063b482a482b562406260527642654250b1502142b8a4b564b5a2b5ba85b265b194b284a25472546582a482b562b0626032321085ba64b842b8b498b2a5ba85b284a254215486b2a482b5629842549131203210a4b842b8b498a2b52194b284b254925491549842549142b8b49871957594915498425491) = box30129_6_gram47_run64 :=
  run_from_eq row30129Orientation.signs 32 41 0x604240717120721042b864b5b26572a42194b284a254925460547063b482a482b562406260527642654250b1502142b8a4b564b5a2b5ba85b265b194b284a25472546582a482b562b0626032321085ba64b842b8b498b2a5ba85b284a254215486b2a482b5629842549131203210a4b842b8b498a2b52194b284b254925491549842549142b8b49871957594915498425491 box30129_6_gram47_run0_eq (run_from_eq row30129Orientation.signs 32 9 0x604240717120721042b864b5b26572a42194b284a254925460547063b482a482b562406260527642654250b1502142b8a4b564b5a2b5ba85b265b194b284a25472546582a482b562b0626032321085ba64b8 box30129_6_gram47_run32_eq (box30129_6_gram47_run64_eq))

def box30129_6_gram47 : Tree 12 := .close 73 0x604240717120721042b864b5b26572a42194b284a254925460547063b482a482b562406260527642654250b1502142b8a4b564b5a2b5ba85b265b194b284a25472546582a482b562b0626032321085ba64b842b8b498b2a5ba85b284a254215486b2a482b5629842549131203210a4b842b8b498a2b52194b284b254925491549842549142b8b49871957594915498425491
private theorem box30129_6_gram47_checked : box30129_6_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram47_run (by decide +kernel)

private def box30129_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram46_right.bind (run row30129Orientation.signs 7 0xb852854242b882b5b2a5a285b284))).map Grid.toRows)
private def box30129_6_gram48_run0 : Option (Grid 12) := box30129_6_gram48_run0Rows.map Grid.ofRows
private theorem box30129_6_gram48_run0_eq : (box30129_6_gram46_right.bind (run row30129Orientation.signs 7 0xb852854242b882b5b2a5a285b284)) = box30129_6_gram48_run0 := by decide +kernel

private theorem box30129_6_gram48_run : box30129_6_gram46_right.bind (run row30129Orientation.signs 7 0xb852854242b882b5b2a5a285b284) = box30129_6_gram48_run0 :=
  box30129_6_gram48_run0_eq

def box30129_6_gram48 : Tree 12 := .close 7 0xb852854242b882b5b2a5a285b284
private theorem box30129_6_gram48_checked : box30129_6_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram48_run (by decide +kernel)

def box30129_6_gram46 : Tree 12 := .split 16 0x42b8b25491545491b49891549842549198549154549142b872a5b49542959154 2 8 (-94628343114333) box30129_6_gram47 box30129_6_gram48
private theorem box30129_6_gram46_checked : box30129_6_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram46_run box30129_6_gram46_left_eq box30129_6_gram46_right_eq box30129_6_gram47_checked box30129_6_gram48_checked

private def box30129_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram45_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b4859154))).map Grid.toRows)
private def box30129_6_gram49_run0 : Option (Grid 12) := box30129_6_gram49_run0Rows.map Grid.ofRows
private theorem box30129_6_gram49_run0_eq : (box30129_6_gram45_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b4859154)) = box30129_6_gram49_run0 := by decide +kernel

private theorem box30129_6_gram49_run : box30129_6_gram45_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b4859154) = box30129_6_gram49_run0 :=
  box30129_6_gram49_run0_eq

private def box30129_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram49_run0 0 0 2 8 (-94628343114333) false).map Grid.toRows)
private def box30129_6_gram49_left : Option (Grid 12) := box30129_6_gram49_leftRows.map Grid.ofRows
private theorem box30129_6_gram49_left_eq : splitChild? row30129Orientation.signs box30129_6_gram49_run0 0 0 2 8 (-94628343114333) false = box30129_6_gram49_left := by decide +kernel

private def box30129_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram49_run0 0 0 2 8 (-94628343114333) true).map Grid.toRows)
private def box30129_6_gram49_right : Option (Grid 12) := box30129_6_gram49_rightRows.map Grid.ofRows
private theorem box30129_6_gram49_right_eq : splitChild? row30129Orientation.signs box30129_6_gram49_run0 0 0 2 8 (-94628343114333) true = box30129_6_gram49_right := by decide +kernel

private def box30129_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram49_left.bind (run row30129Orientation.signs 6 0x42513120b294219442b89852))).map Grid.toRows)
private def box30129_6_gram50_run0 : Option (Grid 12) := box30129_6_gram50_run0Rows.map Grid.ofRows
private theorem box30129_6_gram50_run0_eq : (box30129_6_gram49_left.bind (run row30129Orientation.signs 6 0x42513120b294219442b89852)) = box30129_6_gram50_run0 := by decide +kernel

private theorem box30129_6_gram50_run : box30129_6_gram49_left.bind (run row30129Orientation.signs 6 0x42513120b294219442b89852) = box30129_6_gram50_run0 :=
  box30129_6_gram50_run0_eq

private def box30129_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram50_run0 0 0 5 8 (-110862914038572) false).map Grid.toRows)
private def box30129_6_gram50_left : Option (Grid 12) := box30129_6_gram50_leftRows.map Grid.ofRows
private theorem box30129_6_gram50_left_eq : splitChild? row30129Orientation.signs box30129_6_gram50_run0 0 0 5 8 (-110862914038572) false = box30129_6_gram50_left := by decide +kernel

private def box30129_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram50_run0 0 0 5 8 (-110862914038572) true).map Grid.toRows)
private def box30129_6_gram50_right : Option (Grid 12) := box30129_6_gram50_rightRows.map Grid.ofRows
private theorem box30129_6_gram50_right_eq : splitChild? row30129Orientation.signs box30129_6_gram50_run0 0 0 5 8 (-110862914038572) true = box30129_6_gram50_right := by decide +kernel

private def box30129_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram50_left.bind (run row30129Orientation.signs 32 0xa07171207210a097a0b572a57195b0657564b0547063905260524052764265429042504250b1645172306120321042b864b560b572a5b2657654b1a2b0624062a952b0526052654250b1645142b864b5a2b561b5b2a5a285b2846582b06261526542603250213120321085ba61ba42b8a6b564b5b2a5ba85a28586b265b261a2b052a0523120321085baa9b5a6b5a2b5ba85b1942194b28464b842b8b5a8759886b5b2a5b485a285b185))).map Grid.toRows)
private def box30129_6_gram51_run0 : Option (Grid 12) := box30129_6_gram51_run0Rows.map Grid.ofRows
private theorem box30129_6_gram51_run0_eq : (box30129_6_gram50_left.bind (run row30129Orientation.signs 32 0xa07171207210a097a0b572a57195b0657564b0547063905260524052764265429042504250b1645172306120321042b864b560b572a5b2657654b1a2b0624062a952b0526052654250b1645142b864b5a2b561b5b2a5a285b2846582b06261526542603250213120321085ba61ba42b8a6b564b5b2a5ba85a28586b265b261a2b052a0523120321085baa9b5a6b5a2b5ba85b1942194b28464b842b8b5a8759886b5b2a5b485a285b185)) = box30129_6_gram51_run0 := by decide +kernel

private def box30129_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram51_run0.bind (run row30129Orientation.signs 32 0xa07171207210a097a0b572a57195b0657564b0547063905260524052764265429042504250b1645172306120321042b864b560b572a5b2657654b1a2b0624062a952b0526052654250b1645142b864b5a2b561b5b2a5a285b2846582b062615265426032502131203210))).map Grid.toRows)
private def box30129_6_gram51_run32 : Option (Grid 12) := box30129_6_gram51_run32Rows.map Grid.ofRows
private theorem box30129_6_gram51_run32_eq : (box30129_6_gram51_run0.bind (run row30129Orientation.signs 32 0xa07171207210a097a0b572a57195b0657564b0547063905260524052764265429042504250b1645172306120321042b864b560b572a5b2657654b1a2b0624062a952b0526052654250b1645142b864b5a2b561b5b2a5a285b2846582b062615265426032502131203210)) = box30129_6_gram51_run32 := by decide +kernel

private def box30129_6_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram51_run32.bind (run row30129Orientation.signs 21 0xa07171207210a097a0b572a57195b0657564b0547063905260524052764265429042504250b164517230))).map Grid.toRows)
private def box30129_6_gram51_run64 : Option (Grid 12) := box30129_6_gram51_run64Rows.map Grid.ofRows
private theorem box30129_6_gram51_run64_eq : (box30129_6_gram51_run32.bind (run row30129Orientation.signs 21 0xa07171207210a097a0b572a57195b0657564b0547063905260524052764265429042504250b164517230)) = box30129_6_gram51_run64 := by decide +kernel

private theorem box30129_6_gram51_run : box30129_6_gram50_left.bind (run row30129Orientation.signs 85 0xa07171207210a097a0b572a57195b0657564b0547063905260524052764265429042504250b1645172306120321042b864b560b572a5b2657654b1a2b0624062a952b0526052654250b1645142b864b5a2b561b5b2a5a285b2846582b06261526542603250213120321085ba61ba42b8a6b564b5b2a5ba85a28586b265b261a2b052a0523120321085baa9b5a6b5a2b5ba85b1942194b28464b842b8b5a8759886b5b2a5b485a285b185) = box30129_6_gram51_run64 :=
  run_from_eq row30129Orientation.signs 32 53 0xa07171207210a097a0b572a57195b0657564b0547063905260524052764265429042504250b1645172306120321042b864b560b572a5b2657654b1a2b0624062a952b0526052654250b1645142b864b5a2b561b5b2a5a285b2846582b06261526542603250213120321085ba61ba42b8a6b564b5b2a5ba85a28586b265b261a2b052a0523120321085baa9b5a6b5a2b5ba85b1942194b28464b842b8b5a8759886b5b2a5b485a285b185 box30129_6_gram51_run0_eq (run_from_eq row30129Orientation.signs 32 21 0xa07171207210a097a0b572a57195b0657564b0547063905260524052764265429042504250b1645172306120321042b864b560b572a5b2657654b1a2b0624062a952b0526052654250b1645142b864b5a2b561b5b2a5a285b2846582b062615265426032502131203210 box30129_6_gram51_run32_eq (box30129_6_gram51_run64_eq))

def box30129_6_gram51 : Tree 12 := .close 85 0xa07171207210a097a0b572a57195b0657564b0547063905260524052764265429042504250b1645172306120321042b864b560b572a5b2657654b1a2b0624062a952b0526052654250b1645142b864b5a2b561b5b2a5a285b2846582b06261526542603250213120321085ba61ba42b8a6b564b5b2a5ba85a28586b265b261a2b052a0523120321085baa9b5a6b5a2b5ba85b1942194b28464b842b8b5a8759886b5b2a5b485a285b185
private theorem box30129_6_gram51_checked : box30129_6_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram50_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram51_run (by decide +kernel)

private def box30129_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram50_right.bind (run row30129Orientation.signs 7 0xb294b498984242b8b2a572a5a285))).map Grid.toRows)
private def box30129_6_gram52_run0 : Option (Grid 12) := box30129_6_gram52_run0Rows.map Grid.ofRows
private theorem box30129_6_gram52_run0_eq : (box30129_6_gram50_right.bind (run row30129Orientation.signs 7 0xb294b498984242b8b2a572a5a285)) = box30129_6_gram52_run0 := by decide +kernel

private theorem box30129_6_gram52_run : box30129_6_gram50_right.bind (run row30129Orientation.signs 7 0xb294b498984242b8b2a572a5a285) = box30129_6_gram52_run0 :=
  box30129_6_gram52_run0_eq

private def box30129_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram52_run0 0 0 4 5 (92715742484436) false).map Grid.toRows)
private def box30129_6_gram52_left : Option (Grid 12) := box30129_6_gram52_leftRows.map Grid.ofRows
private theorem box30129_6_gram52_left_eq : splitChild? row30129Orientation.signs box30129_6_gram52_run0 0 0 4 5 (92715742484436) false = box30129_6_gram52_left := by decide +kernel

private def box30129_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram52_run0 0 0 4 5 (92715742484436) true).map Grid.toRows)
private def box30129_6_gram52_right : Option (Grid 12) := box30129_6_gram52_rightRows.map Grid.ofRows
private theorem box30129_6_gram52_right_eq : splitChild? row30129Orientation.signs box30129_6_gram52_run0 0 0 4 5 (92715742484436) true = box30129_6_gram52_right := by decide +kernel

private def box30129_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram52_left.bind (run row30129Orientation.signs 32 0x10b5b065b19450747564605460737063b562b4624062b05240527642654250b164517230612061ba42b8a6b564b560b5b265b194b2847254b054706350b2b1a26582b482b0624062605240527642614250b1321042b886b564b5a2b5ba85b265b1946582b562b062603231203210b498b2847254215486b2b052984250213120321064b842b87594b284915421544251))).map Grid.toRows)
private def box30129_6_gram53_run0 : Option (Grid 12) := box30129_6_gram53_run0Rows.map Grid.ofRows
private theorem box30129_6_gram53_run0_eq : (box30129_6_gram52_left.bind (run row30129Orientation.signs 32 0x10b5b065b19450747564605460737063b562b4624062b05240527642654250b164517230612061ba42b8a6b564b560b5b265b194b2847254b054706350b2b1a26582b482b0624062605240527642614250b1321042b886b564b5a2b5ba85b265b1946582b562b062603231203210b498b2847254215486b2b052984250213120321064b842b87594b284915421544251)) = box30129_6_gram53_run0 := by decide +kernel

private def box30129_6_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram53_run0.bind (run row30129Orientation.signs 32 0x10b5b065b19450747564605460737063b562b4624062b05240527642654250b164517230612061ba42b8a6b564b560b5b265b194b2847254b054706350b2b1a26582b482b06240626052405276426142))).map Grid.toRows)
private def box30129_6_gram53_run32 : Option (Grid 12) := box30129_6_gram53_run32Rows.map Grid.ofRows
private theorem box30129_6_gram53_run32_eq : (box30129_6_gram53_run0.bind (run row30129Orientation.signs 32 0x10b5b065b19450747564605460737063b562b4624062b05240527642654250b164517230612061ba42b8a6b564b560b5b265b194b2847254b054706350b2b1a26582b482b06240626052405276426142)) = box30129_6_gram53_run32 := by decide +kernel

private def box30129_6_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram53_run32.bind (run row30129Orientation.signs 8 0x10b5b065b19450747564605460737063))).map Grid.toRows)
private def box30129_6_gram53_run64 : Option (Grid 12) := box30129_6_gram53_run64Rows.map Grid.ofRows
private theorem box30129_6_gram53_run64_eq : (box30129_6_gram53_run32.bind (run row30129Orientation.signs 8 0x10b5b065b19450747564605460737063)) = box30129_6_gram53_run64 := by decide +kernel

private theorem box30129_6_gram53_run : box30129_6_gram52_left.bind (run row30129Orientation.signs 72 0x10b5b065b19450747564605460737063b562b4624062b05240527642654250b164517230612061ba42b8a6b564b560b5b265b194b2847254b054706350b2b1a26582b482b0624062605240527642614250b1321042b886b564b5a2b5ba85b265b1946582b562b062603231203210b498b2847254215486b2b052984250213120321064b842b87594b284915421544251) = box30129_6_gram53_run64 :=
  run_from_eq row30129Orientation.signs 32 40 0x10b5b065b19450747564605460737063b562b4624062b05240527642654250b164517230612061ba42b8a6b564b560b5b265b194b2847254b054706350b2b1a26582b482b0624062605240527642614250b1321042b886b564b5a2b5ba85b265b1946582b562b062603231203210b498b2847254215486b2b052984250213120321064b842b87594b284915421544251 box30129_6_gram53_run0_eq (run_from_eq row30129Orientation.signs 32 8 0x10b5b065b19450747564605460737063b562b4624062b05240527642654250b164517230612061ba42b8a6b564b560b5b265b194b2847254b054706350b2b1a26582b482b06240626052405276426142 box30129_6_gram53_run32_eq (box30129_6_gram53_run64_eq))

def box30129_6_gram53 : Tree 12 := .close 72 0x10b5b065b19450747564605460737063b562b4624062b05240527642654250b164517230612061ba42b8a6b564b560b5b265b194b2847254b054706350b2b1a26582b482b0624062605240527642614250b1321042b886b564b5a2b5ba85b265b1946582b562b062603231203210b498b2847254215486b2b052984250213120321064b842b87594b284915421544251
private theorem box30129_6_gram53_checked : box30129_6_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram53_run (by decide +kernel)

private def box30129_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram52_right.bind (run row30129Orientation.signs 32 0x6541612061ba6198a6b596b586b564b581b560b5ba8596826582b562b062b0526142603250b13210b1942194b28486b2b562b062b052603250213120321064b842b8b4982194b284915498424251))).map Grid.toRows)
private def box30129_6_gram54_run0 : Option (Grid 12) := box30129_6_gram54_run0Rows.map Grid.ofRows
private theorem box30129_6_gram54_run0_eq : (box30129_6_gram52_right.bind (run row30129Orientation.signs 32 0x6541612061ba6198a6b596b586b564b581b560b5ba8596826582b562b062b0526142603250b13210b1942194b28486b2b562b062b052603250213120321064b842b8b4982194b284915498424251)) = box30129_6_gram54_run0 := by decide +kernel

private def box30129_6_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram54_run0.bind (run row30129Orientation.signs 7 0x6541612061ba6198a6b596b586b5))).map Grid.toRows)
private def box30129_6_gram54_run32 : Option (Grid 12) := box30129_6_gram54_run32Rows.map Grid.ofRows
private theorem box30129_6_gram54_run32_eq : (box30129_6_gram54_run0.bind (run row30129Orientation.signs 7 0x6541612061ba6198a6b596b586b5)) = box30129_6_gram54_run32 := by decide +kernel

private theorem box30129_6_gram54_run : box30129_6_gram52_right.bind (run row30129Orientation.signs 39 0x6541612061ba6198a6b596b586b564b581b560b5ba8596826582b562b062b0526142603250b13210b1942194b28486b2b562b062b052603250213120321064b842b8b4982194b284915498424251) = box30129_6_gram54_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0x6541612061ba6198a6b596b586b564b581b560b5ba8596826582b562b062b0526142603250b13210b1942194b28486b2b562b062b052603250213120321064b842b8b4982194b284915498424251 box30129_6_gram54_run0_eq (box30129_6_gram54_run32_eq)

def box30129_6_gram54 : Tree 12 := .close 39 0x6541612061ba6198a6b596b586b564b581b560b5ba8596826582b562b062b0526142603250b13210b1942194b28486b2b562b062b052603250213120321064b842b8b4982194b284915498424251
private theorem box30129_6_gram54_checked : box30129_6_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram54_run (by decide +kernel)

def box30129_6_gram52 : Tree 12 := .split 7 0xb294b498984242b8b2a572a5a285 4 5 (92715742484436) box30129_6_gram53 box30129_6_gram54
private theorem box30129_6_gram52_checked : box30129_6_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram50_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram52_run box30129_6_gram52_left_eq box30129_6_gram52_right_eq box30129_6_gram53_checked box30129_6_gram54_checked

def box30129_6_gram50 : Tree 12 := .split 6 0x42513120b294219442b89852 5 8 (-110862914038572) box30129_6_gram51 box30129_6_gram52
private theorem box30129_6_gram50_checked : box30129_6_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram49_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram50_run box30129_6_gram50_left_eq box30129_6_gram50_right_eq box30129_6_gram51_checked box30129_6_gram52_checked

private def box30129_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram49_right.bind (run row30129Orientation.signs 20 0x65b465826482b56264b842b8b49882b5b28486b285b29842425142b882b52194b28442b8b2a5a285))).map Grid.toRows)
private def box30129_6_gram55_run0 : Option (Grid 12) := box30129_6_gram55_run0Rows.map Grid.ofRows
private theorem box30129_6_gram55_run0_eq : (box30129_6_gram49_right.bind (run row30129Orientation.signs 20 0x65b465826482b56264b842b8b49882b5b28486b285b29842425142b882b52194b28442b8b2a5a285)) = box30129_6_gram55_run0 := by decide +kernel

private theorem box30129_6_gram55_run : box30129_6_gram49_right.bind (run row30129Orientation.signs 20 0x65b465826482b56264b842b8b49882b5b28486b285b29842425142b882b52194b28442b8b2a5a285) = box30129_6_gram55_run0 :=
  box30129_6_gram55_run0_eq

def box30129_6_gram55 : Tree 12 := .close 20 0x65b465826482b56264b842b8b49882b5b28486b285b29842425142b882b52194b28442b8b2a5a285
private theorem box30129_6_gram55_checked : box30129_6_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram55_run (by decide +kernel)

def box30129_6_gram49 : Tree 12 := .split 6 0x42512194425142b8b4859154 2 8 (-94628343114333) box30129_6_gram50 box30129_6_gram55
private theorem box30129_6_gram49_checked : box30129_6_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram49_run box30129_6_gram49_left_eq box30129_6_gram49_right_eq box30129_6_gram50_checked box30129_6_gram55_checked

def box30129_6_gram45 : Tree 12 := .split 9 0x85bab2a5ba85a28585ba21a5ba85a28586b5 4 5 (69984104083915) box30129_6_gram46 box30129_6_gram49
private theorem box30129_6_gram45_checked : box30129_6_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram45_run box30129_6_gram45_left_eq box30129_6_gram45_right_eq box30129_6_gram46_checked box30129_6_gram49_checked

private theorem box30129_6_gram56_run : box30129_6_gram44_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram44_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram44_right

private def box30129_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram44_right 0 0 4 5 (69984104083915) false).map Grid.toRows)
private def box30129_6_gram56_left : Option (Grid 12) := box30129_6_gram56_leftRows.map Grid.ofRows
private theorem box30129_6_gram56_left_eq : splitChild? row30129Orientation.signs box30129_6_gram44_right 0 0 4 5 (69984104083915) false = box30129_6_gram56_left := by decide +kernel

private def box30129_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram44_right 0 0 4 5 (69984104083915) true).map Grid.toRows)
private def box30129_6_gram56_right : Option (Grid 12) := box30129_6_gram56_rightRows.map Grid.ofRows
private theorem box30129_6_gram56_right_eq : splitChild? row30129Orientation.signs box30129_6_gram44_right 0 0 4 5 (69984104083915) true = box30129_6_gram56_right := by decide +kernel

private def box30129_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram56_left.bind (run row30129Orientation.signs 7 0xb487b754875454b9b495b4857594))).map Grid.toRows)
private def box30129_6_gram57_run0 : Option (Grid 12) := box30129_6_gram57_run0Rows.map Grid.ofRows
private theorem box30129_6_gram57_run0_eq : (box30129_6_gram56_left.bind (run row30129Orientation.signs 7 0xb487b754875454b9b495b4857594)) = box30129_6_gram57_run0 := by decide +kernel

private theorem box30129_6_gram57_run : box30129_6_gram56_left.bind (run row30129Orientation.signs 7 0xb487b754875454b9b495b4857594) = box30129_6_gram57_run0 :=
  box30129_6_gram57_run0_eq

def box30129_6_gram57 : Tree 12 := .close 7 0xb487b754875454b9b495b4857594
private theorem box30129_6_gram57_checked : box30129_6_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram57_run (by decide +kernel)

private def box30129_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram56_right.bind (run row30129Orientation.signs 2 0xb4959154))).map Grid.toRows)
private def box30129_6_gram58_run0 : Option (Grid 12) := box30129_6_gram58_run0Rows.map Grid.ofRows
private theorem box30129_6_gram58_run0_eq : (box30129_6_gram56_right.bind (run row30129Orientation.signs 2 0xb4959154)) = box30129_6_gram58_run0 := by decide +kernel

private theorem box30129_6_gram58_run : box30129_6_gram56_right.bind (run row30129Orientation.signs 2 0xb4959154) = box30129_6_gram58_run0 :=
  box30129_6_gram58_run0_eq

private def box30129_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram58_run0 0 0 2 8 (-94628343114333) false).map Grid.toRows)
private def box30129_6_gram58_left : Option (Grid 12) := box30129_6_gram58_leftRows.map Grid.ofRows
private theorem box30129_6_gram58_left_eq : splitChild? row30129Orientation.signs box30129_6_gram58_run0 0 0 2 8 (-94628343114333) false = box30129_6_gram58_left := by decide +kernel

private def box30129_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram58_run0 0 0 2 8 (-94628343114333) true).map Grid.toRows)
private def box30129_6_gram58_right : Option (Grid 12) := box30129_6_gram58_rightRows.map Grid.ofRows
private theorem box30129_6_gram58_right_eq : splitChild? row30129Orientation.signs box30129_6_gram58_run0 0 0 2 8 (-94628343114333) true = box30129_6_gram58_right := by decide +kernel

private def box30129_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram58_left.bind (run row30129Orientation.signs 18 0x425142b886b5b26521946582425142b886b5b2652194658242b886b5b285b26565828652))).map Grid.toRows)
private def box30129_6_gram59_run0 : Option (Grid 12) := box30129_6_gram59_run0Rows.map Grid.ofRows
private theorem box30129_6_gram59_run0_eq : (box30129_6_gram58_left.bind (run row30129Orientation.signs 18 0x425142b886b5b26521946582425142b886b5b2652194658242b886b5b285b26565828652)) = box30129_6_gram59_run0 := by decide +kernel

private theorem box30129_6_gram59_run : box30129_6_gram58_left.bind (run row30129Orientation.signs 18 0x425142b886b5b26521946582425142b886b5b2652194658242b886b5b285b26565828652) = box30129_6_gram59_run0 :=
  box30129_6_gram59_run0_eq

private def box30129_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram59_run0 0 0 5 8 (-51179151512125) false).map Grid.toRows)
private def box30129_6_gram59_left : Option (Grid 12) := box30129_6_gram59_leftRows.map Grid.ofRows
private theorem box30129_6_gram59_left_eq : splitChild? row30129Orientation.signs box30129_6_gram59_run0 0 0 5 8 (-51179151512125) false = box30129_6_gram59_left := by decide +kernel

private def box30129_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram59_run0 0 0 5 8 (-51179151512125) true).map Grid.toRows)
private def box30129_6_gram59_right : Option (Grid 12) := box30129_6_gram59_rightRows.map Grid.ofRows
private theorem box30129_6_gram59_right_eq : splitChild? row30129Orientation.signs box30129_6_gram59_run0 0 0 5 8 (-51179151512125) true = box30129_6_gram59_right := by decide +kernel

private def box30129_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram59_left.bind (run row30129Orientation.signs 10 0x658264b842b886b5b265658286b5b485b2856582))).map Grid.toRows)
private def box30129_6_gram60_run0 : Option (Grid 12) := box30129_6_gram60_run0Rows.map Grid.ofRows
private theorem box30129_6_gram60_run0_eq : (box30129_6_gram59_left.bind (run row30129Orientation.signs 10 0x658264b842b886b5b265658286b5b485b2856582)) = box30129_6_gram60_run0 := by decide +kernel

private theorem box30129_6_gram60_run : box30129_6_gram59_left.bind (run row30129Orientation.signs 10 0x658264b842b886b5b265658286b5b485b2856582) = box30129_6_gram60_run0 :=
  box30129_6_gram60_run0_eq

private def box30129_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram60_run0 0 0 4 5 (92715742484436) false).map Grid.toRows)
private def box30129_6_gram60_left : Option (Grid 12) := box30129_6_gram60_leftRows.map Grid.ofRows
private theorem box30129_6_gram60_left_eq : splitChild? row30129Orientation.signs box30129_6_gram60_run0 0 0 4 5 (92715742484436) false = box30129_6_gram60_left := by decide +kernel

private def box30129_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram60_run0 0 0 4 5 (92715742484436) true).map Grid.toRows)
private def box30129_6_gram60_right : Option (Grid 12) := box30129_6_gram60_rightRows.map Grid.ofRows
private theorem box30129_6_gram60_right_eq : splitChild? row30129Orientation.signs box30129_6_gram60_run0 0 0 4 5 (92715742484436) true = box30129_6_gram60_right := by decide +kernel

private def box30129_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram60_left.bind (run row30129Orientation.signs 4 0x8542428582544251))).map Grid.toRows)
private def box30129_6_gram61_run0 : Option (Grid 12) := box30129_6_gram61_run0Rows.map Grid.ofRows
private theorem box30129_6_gram61_run0_eq : (box30129_6_gram60_left.bind (run row30129Orientation.signs 4 0x8542428582544251)) = box30129_6_gram61_run0 := by decide +kernel

private theorem box30129_6_gram61_run : box30129_6_gram60_left.bind (run row30129Orientation.signs 4 0x8542428582544251) = box30129_6_gram61_run0 :=
  box30129_6_gram61_run0_eq

def box30129_6_gram61 : Tree 12 := .close 4 0x8542428582544251
private theorem box30129_6_gram61_checked : box30129_6_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram61_run (by decide +kernel)

private def box30129_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram60_right.bind (run row30129Orientation.signs 17 0x205150412194406260524052504140626052502142b864b5b4852194915464524251))).map Grid.toRows)
private def box30129_6_gram62_run0 : Option (Grid 12) := box30129_6_gram62_run0Rows.map Grid.ofRows
private theorem box30129_6_gram62_run0_eq : (box30129_6_gram60_right.bind (run row30129Orientation.signs 17 0x205150412194406260524052504140626052502142b864b5b4852194915464524251)) = box30129_6_gram62_run0 := by decide +kernel

private theorem box30129_6_gram62_run : box30129_6_gram60_right.bind (run row30129Orientation.signs 17 0x205150412194406260524052504140626052502142b864b5b4852194915464524251) = box30129_6_gram62_run0 :=
  box30129_6_gram62_run0_eq

def box30129_6_gram62 : Tree 12 := .close 17 0x205150412194406260524052504140626052502142b864b5b4852194915464524251
private theorem box30129_6_gram62_checked : box30129_6_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram62_run (by decide +kernel)

def box30129_6_gram60 : Tree 12 := .split 10 0x658264b842b886b5b265658286b5b485b2856582 4 5 (92715742484436) box30129_6_gram61 box30129_6_gram62
private theorem box30129_6_gram60_checked : box30129_6_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram60_run box30129_6_gram60_left_eq box30129_6_gram60_right_eq box30129_6_gram61_checked box30129_6_gram62_checked

private def box30129_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram59_right.bind (run row30129Orientation.signs 21 0x984298414285816598b481a46582b48285626152614264b842b8b28686b5b485a485b285219465828652))).map Grid.toRows)
private def box30129_6_gram63_run0 : Option (Grid 12) := box30129_6_gram63_run0Rows.map Grid.ofRows
private theorem box30129_6_gram63_run0_eq : (box30129_6_gram59_right.bind (run row30129Orientation.signs 21 0x984298414285816598b481a46582b48285626152614264b842b8b28686b5b485a485b285219465828652)) = box30129_6_gram63_run0 := by decide +kernel

private theorem box30129_6_gram63_run : box30129_6_gram59_right.bind (run row30129Orientation.signs 21 0x984298414285816598b481a46582b48285626152614264b842b8b28686b5b485a485b285219465828652) = box30129_6_gram63_run0 :=
  box30129_6_gram63_run0_eq

def box30129_6_gram63 : Tree 12 := .close 21 0x984298414285816598b481a46582b48285626152614264b842b8b28686b5b485a485b285219465828652
private theorem box30129_6_gram63_checked : box30129_6_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram63_run (by decide +kernel)

def box30129_6_gram59 : Tree 12 := .split 18 0x425142b886b5b26521946582425142b886b5b2652194658242b886b5b285b26565828652 5 8 (-51179151512125) box30129_6_gram60 box30129_6_gram63
private theorem box30129_6_gram59_checked : box30129_6_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram59_run box30129_6_gram59_left_eq box30129_6_gram59_right_eq box30129_6_gram60_checked box30129_6_gram63_checked

private def box30129_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram58_right.bind (run row30129Orientation.signs 7 0x425121944251219442b8b2656582))).map Grid.toRows)
private def box30129_6_gram64_run0 : Option (Grid 12) := box30129_6_gram64_run0Rows.map Grid.ofRows
private theorem box30129_6_gram64_run0_eq : (box30129_6_gram58_right.bind (run row30129Orientation.signs 7 0x425121944251219442b8b2656582)) = box30129_6_gram64_run0 := by decide +kernel

private theorem box30129_6_gram64_run : box30129_6_gram58_right.bind (run row30129Orientation.signs 7 0x425121944251219442b8b2656582) = box30129_6_gram64_run0 :=
  box30129_6_gram64_run0_eq

private def box30129_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram64_run0 0 0 5 8 (-51179151512125) false).map Grid.toRows)
private def box30129_6_gram64_left : Option (Grid 12) := box30129_6_gram64_leftRows.map Grid.ofRows
private theorem box30129_6_gram64_left_eq : splitChild? row30129Orientation.signs box30129_6_gram64_run0 0 0 5 8 (-51179151512125) false = box30129_6_gram64_left := by decide +kernel

private def box30129_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram64_run0 0 0 5 8 (-51179151512125) true).map Grid.toRows)
private def box30129_6_gram64_right : Option (Grid 12) := box30129_6_gram64_rightRows.map Grid.ofRows
private theorem box30129_6_gram64_right_eq : splitChild? row30129Orientation.signs box30129_6_gram64_run0 0 0 5 8 (-51179151512125) true = box30129_6_gram64_right := by decide +kernel

private def box30129_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram64_left.bind (run row30129Orientation.signs 16 0xb9849842425154b8b498b5629842b284425142b8b4982194984242b8b2859852))).map Grid.toRows)
private def box30129_6_gram65_run0 : Option (Grid 12) := box30129_6_gram65_run0Rows.map Grid.ofRows
private theorem box30129_6_gram65_run0_eq : (box30129_6_gram64_left.bind (run row30129Orientation.signs 16 0xb9849842425154b8b498b5629842b284425142b8b4982194984242b8b2859852)) = box30129_6_gram65_run0 := by decide +kernel

private theorem box30129_6_gram65_run : box30129_6_gram64_left.bind (run row30129Orientation.signs 16 0xb9849842425154b8b498b5629842b284425142b8b4982194984242b8b2859852) = box30129_6_gram65_run0 :=
  box30129_6_gram65_run0_eq

def box30129_6_gram65 : Tree 12 := .close 16 0xb9849842425154b8b498b5629842b284425142b8b4982194984242b8b2859852
private theorem box30129_6_gram65_checked : box30129_6_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram65_run (by decide +kernel)

private def box30129_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram64_right.bind (run row30129Orientation.signs 9 0x82545482854242b8b485b285b26565828652))).map Grid.toRows)
private def box30129_6_gram66_run0 : Option (Grid 12) := box30129_6_gram66_run0Rows.map Grid.ofRows
private theorem box30129_6_gram66_run0_eq : (box30129_6_gram64_right.bind (run row30129Orientation.signs 9 0x82545482854242b8b485b285b26565828652)) = box30129_6_gram66_run0 := by decide +kernel

private theorem box30129_6_gram66_run : box30129_6_gram64_right.bind (run row30129Orientation.signs 9 0x82545482854242b8b485b285b26565828652) = box30129_6_gram66_run0 :=
  box30129_6_gram66_run0_eq

def box30129_6_gram66 : Tree 12 := .close 9 0x82545482854242b8b485b285b26565828652
private theorem box30129_6_gram66_checked : box30129_6_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram66_run (by decide +kernel)

def box30129_6_gram64 : Tree 12 := .split 7 0x425121944251219442b8b2656582 5 8 (-51179151512125) box30129_6_gram65 box30129_6_gram66
private theorem box30129_6_gram64_checked : box30129_6_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram58_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram64_run box30129_6_gram64_left_eq box30129_6_gram64_right_eq box30129_6_gram65_checked box30129_6_gram66_checked

def box30129_6_gram58 : Tree 12 := .split 2 0xb4959154 2 8 (-94628343114333) box30129_6_gram59 box30129_6_gram64
private theorem box30129_6_gram58_checked : box30129_6_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram56_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram58_run box30129_6_gram58_left_eq box30129_6_gram58_right_eq box30129_6_gram59_checked box30129_6_gram64_checked

def box30129_6_gram56 : Tree 12 := .split 0 0x0 4 5 (69984104083915) box30129_6_gram57 box30129_6_gram58
private theorem box30129_6_gram56_checked : box30129_6_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram56_run box30129_6_gram56_left_eq box30129_6_gram56_right_eq box30129_6_gram57_checked box30129_6_gram58_checked

def box30129_6_gram44 : Tree 12 := .split 0 0x0 5 8 (-82294194938272) box30129_6_gram45 box30129_6_gram56
theorem box30129_6_gram44_checked : box30129_6_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram44_run box30129_6_gram44_left_eq box30129_6_gram44_right_eq box30129_6_gram45_checked box30129_6_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
