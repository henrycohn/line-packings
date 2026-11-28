module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.Bounds

/-! # Gram checks for row 30129 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_3_gram42_run : box30129_3_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram2_right

private def box30129_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram2_right 0 0 5 8 (-80397301665817) false).map Grid.toRows)
private def box30129_3_gram42_left : Option (Grid 12) := box30129_3_gram42_leftRows.map Grid.ofRows
private theorem box30129_3_gram42_left_eq : splitChild? row30129Orientation.signs box30129_3_gram2_right 0 0 5 8 (-80397301665817) false = box30129_3_gram42_left := by decide +kernel

private def box30129_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram2_right 0 0 5 8 (-80397301665817) true).map Grid.toRows)
private def box30129_3_gram42_right : Option (Grid 12) := box30129_3_gram42_rightRows.map Grid.ofRows
private theorem box30129_3_gram42_right_eq : splitChild? row30129Orientation.signs box30129_3_gram2_right 0 0 5 8 (-80397301665817) true = box30129_3_gram42_right := by decide +kernel

private def box30129_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram42_left.bind (run row30129Orientation.signs 5 0x85baba8585baba8586b5))).map Grid.toRows)
private def box30129_3_gram43_run0 : Option (Grid 12) := box30129_3_gram43_run0Rows.map Grid.ofRows
private theorem box30129_3_gram43_run0_eq : (box30129_3_gram42_left.bind (run row30129Orientation.signs 5 0x85baba8585baba8586b5)) = box30129_3_gram43_run0 := by decide +kernel

private theorem box30129_3_gram43_run : box30129_3_gram42_left.bind (run row30129Orientation.signs 5 0x85baba8585baba8586b5) = box30129_3_gram43_run0 :=
  box30129_3_gram43_run0_eq

private def box30129_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram43_run0 0 0 4 5 (67434296973385) false).map Grid.toRows)
private def box30129_3_gram43_left : Option (Grid 12) := box30129_3_gram43_leftRows.map Grid.ofRows
private theorem box30129_3_gram43_left_eq : splitChild? row30129Orientation.signs box30129_3_gram43_run0 0 0 4 5 (67434296973385) false = box30129_3_gram43_left := by decide +kernel

private def box30129_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram43_run0 0 0 4 5 (67434296973385) true).map Grid.toRows)
private def box30129_3_gram43_right : Option (Grid 12) := box30129_3_gram43_rightRows.map Grid.ofRows
private theorem box30129_3_gram43_right_eq : splitChild? row30129Orientation.signs box30129_3_gram43_run0 0 0 4 5 (67434296973385) true = box30129_3_gram43_right := by decide +kernel

private def box30129_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram43_left.bind (run row30129Orientation.signs 32 0x2194b2849154a4b842b8a2b5b284b25442b8b498a2857594b2549842549142b8b498b25491549842549185ba42b89854b2549154549142b8b2a572a5b4954295ba85a2859154))).map Grid.toRows)
private def box30129_3_gram44_run0 : Option (Grid 12) := box30129_3_gram44_run0Rows.map Grid.ofRows
private theorem box30129_3_gram44_run0_eq : (box30129_3_gram43_left.bind (run row30129Orientation.signs 32 0x2194b2849154a4b842b8a2b5b284b25442b8b498a2857594b2549842549142b8b498b25491549842549185ba42b89854b2549154549142b8b2a572a5b4954295ba85a2859154)) = box30129_3_gram44_run0 := by decide +kernel

private def box30129_3_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram44_run0.bind (run row30129Orientation.signs 3 0x2194b2849154))).map Grid.toRows)
private def box30129_3_gram44_run32 : Option (Grid 12) := box30129_3_gram44_run32Rows.map Grid.ofRows
private theorem box30129_3_gram44_run32_eq : (box30129_3_gram44_run0.bind (run row30129Orientation.signs 3 0x2194b2849154)) = box30129_3_gram44_run32 := by decide +kernel

private theorem box30129_3_gram44_run : box30129_3_gram43_left.bind (run row30129Orientation.signs 35 0x2194b2849154a4b842b8a2b5b284b25442b8b498a2857594b2549842549142b8b498b25491549842549185ba42b89854b2549154549142b8b2a572a5b4954295ba85a2859154) = box30129_3_gram44_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x2194b2849154a4b842b8a2b5b284b25442b8b498a2857594b2549842549142b8b498b25491549842549185ba42b89854b2549154549142b8b2a572a5b4954295ba85a2859154 box30129_3_gram44_run0_eq (box30129_3_gram44_run32_eq)

private def box30129_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram44_run32 0 0 2 8 (-90287821381417) false).map Grid.toRows)
private def box30129_3_gram44_left : Option (Grid 12) := box30129_3_gram44_leftRows.map Grid.ofRows
private theorem box30129_3_gram44_left_eq : splitChild? row30129Orientation.signs box30129_3_gram44_run32 0 0 2 8 (-90287821381417) false = box30129_3_gram44_left := by decide +kernel

private def box30129_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram44_run32 0 0 2 8 (-90287821381417) true).map Grid.toRows)
private def box30129_3_gram44_right : Option (Grid 12) := box30129_3_gram44_rightRows.map Grid.ofRows
private theorem box30129_3_gram44_right_eq : splitChild? row30129Orientation.signs box30129_3_gram44_run32 0 0 2 8 (-90287821381417) true = box30129_3_gram44_right := by decide +kernel

private def box30129_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram44_left.bind (run row30129Orientation.signs 32 0x604264a1407161ba74b942a8a6b5a4b564b5a2b5a1b560b5b7a57195ba8575a4b194a2547063a482b562b0626152b052a642764285426542614260325021321085ba42b8b49864b5a2b5ba85b26572a4b284b754a25472542154a6826582a482b56298423120321064b842b8b498a2b5b284215486b29842))).map Grid.toRows)
private def box30129_3_gram45_run0 : Option (Grid 12) := box30129_3_gram45_run0Rows.map Grid.ofRows
private theorem box30129_3_gram45_run0_eq : (box30129_3_gram44_left.bind (run row30129Orientation.signs 32 0x604264a1407161ba74b942a8a6b5a4b564b5a2b5a1b560b5b7a57195ba8575a4b194a2547063a482b562b0626152b052a642764285426542614260325021321085ba42b8b49864b5a2b5ba85b26572a4b284b754a25472542154a6826582a482b56298423120321064b842b8b498a2b5b284215486b29842)) = box30129_3_gram45_run0 := by decide +kernel

private def box30129_3_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram45_run0.bind (run row30129Orientation.signs 28 0x604264a1407161ba74b942a8a6b5a4b564b5a2b5a1b560b5b7a57195ba8575a4b194a2547063a482b562b0626152b052a642764285426542))).map Grid.toRows)
private def box30129_3_gram45_run32 : Option (Grid 12) := box30129_3_gram45_run32Rows.map Grid.ofRows
private theorem box30129_3_gram45_run32_eq : (box30129_3_gram45_run0.bind (run row30129Orientation.signs 28 0x604264a1407161ba74b942a8a6b5a4b564b5a2b5a1b560b5b7a57195ba8575a4b194a2547063a482b562b0626152b052a642764285426542)) = box30129_3_gram45_run32 := by decide +kernel

private theorem box30129_3_gram45_run : box30129_3_gram44_left.bind (run row30129Orientation.signs 60 0x604264a1407161ba74b942a8a6b5a4b564b5a2b5a1b560b5b7a57195ba8575a4b194a2547063a482b562b0626152b052a642764285426542614260325021321085ba42b8b49864b5a2b5ba85b26572a4b284b754a25472542154a6826582a482b56298423120321064b842b8b498a2b5b284215486b29842) = box30129_3_gram45_run32 :=
  run_from_eq row30129Orientation.signs 32 28 0x604264a1407161ba74b942a8a6b5a4b564b5a2b5a1b560b5b7a57195ba8575a4b194a2547063a482b562b0626152b052a642764285426542614260325021321085ba42b8b49864b5a2b5ba85b26572a4b284b754a25472542154a6826582a482b56298423120321064b842b8b498a2b5b284215486b29842 box30129_3_gram45_run0_eq (box30129_3_gram45_run32_eq)

def box30129_3_gram45 : Tree 12 := .close 60 0x604264a1407161ba74b942a8a6b5a4b564b5a2b5a1b560b5b7a57195ba8575a4b194a2547063a482b562b0626152b052a642764285426542614260325021321085ba42b8b49864b5a2b5ba85b26572a4b284b754a25472542154a6826582a482b56298423120321064b842b8b498a2b5b284215486b29842
private theorem box30129_3_gram45_checked : box30129_3_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram45_run (by decide +kernel)

private def box30129_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram44_right.bind (run row30129Orientation.signs 11 0xb2a8a2b582b5b2a5a285b284ba54b582b482a4825491))).map Grid.toRows)
private def box30129_3_gram46_run0 : Option (Grid 12) := box30129_3_gram46_run0Rows.map Grid.ofRows
private theorem box30129_3_gram46_run0_eq : (box30129_3_gram44_right.bind (run row30129Orientation.signs 11 0xb2a8a2b582b5b2a5a285b284ba54b582b482a4825491)) = box30129_3_gram46_run0 := by decide +kernel

private theorem box30129_3_gram46_run : box30129_3_gram44_right.bind (run row30129Orientation.signs 11 0xb2a8a2b582b5b2a5a285b284ba54b582b482a4825491) = box30129_3_gram46_run0 :=
  box30129_3_gram46_run0_eq

def box30129_3_gram46 : Tree 12 := .close 11 0xb2a8a2b582b5b2a5a285b284ba54b582b482a4825491
private theorem box30129_3_gram46_checked : box30129_3_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram46_run (by decide +kernel)

def box30129_3_gram44 : Tree 12 := .split 35 0x2194b2849154a4b842b8a2b5b284b25442b8b498a2857594b2549842549142b8b498b25491549842549185ba42b89854b2549154549142b8b2a572a5b4954295ba85a2859154 2 8 (-90287821381417) box30129_3_gram45 box30129_3_gram46
private theorem box30129_3_gram44_checked : box30129_3_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram44_run box30129_3_gram44_left_eq box30129_3_gram44_right_eq box30129_3_gram45_checked box30129_3_gram46_checked

private def box30129_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram43_right.bind (run row30129Orientation.signs 17 0x4251b2a5a2852194425185ba42b8b2a5ba85a28585ba21a5ba85b485a28575949154))).map Grid.toRows)
private def box30129_3_gram47_run0 : Option (Grid 12) := box30129_3_gram47_run0Rows.map Grid.ofRows
private theorem box30129_3_gram47_run0_eq : (box30129_3_gram43_right.bind (run row30129Orientation.signs 17 0x4251b2a5a2852194425185ba42b8b2a5ba85a28585ba21a5ba85b485a28575949154)) = box30129_3_gram47_run0 := by decide +kernel

private theorem box30129_3_gram47_run : box30129_3_gram43_right.bind (run row30129Orientation.signs 17 0x4251b2a5a2852194425185ba42b8b2a5ba85a28585ba21a5ba85b485a28575949154) = box30129_3_gram47_run0 :=
  box30129_3_gram47_run0_eq

private def box30129_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram47_run0 0 0 2 8 (-90287821381417) false).map Grid.toRows)
private def box30129_3_gram47_left : Option (Grid 12) := box30129_3_gram47_leftRows.map Grid.ofRows
private theorem box30129_3_gram47_left_eq : splitChild? row30129Orientation.signs box30129_3_gram47_run0 0 0 2 8 (-90287821381417) false = box30129_3_gram47_left := by decide +kernel

private def box30129_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram47_run0 0 0 2 8 (-90287821381417) true).map Grid.toRows)
private def box30129_3_gram47_right : Option (Grid 12) := box30129_3_gram47_rightRows.map Grid.ofRows
private theorem box30129_3_gram47_right_eq : splitChild? row30129Orientation.signs box30129_3_gram47_run0 0 0 2 8 (-90287821381417) true = box30129_3_gram47_right := by decide +kernel

private def box30129_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram47_left.bind (run row30129Orientation.signs 32 0x85ba42b8b265b194b284765486b2ba826582b062b052603250b150213120321085ba64b942b8b498b265b1942194b28486b2ba8296826582b562b062b0529842603250213120321042b8b49864b5b2652194b28486b26582b56298423120321085baa4b864b842b8b498b2652194b28486b2ba826582b562984242b8b265b28486b2658242b8b265b28486b2658242b8b26586b26582a2b572a5b28486b242b8b284b498a2b5b294984242513120b4982194984242b89852))).map Grid.toRows)
private def box30129_3_gram48_run0 : Option (Grid 12) := box30129_3_gram48_run0Rows.map Grid.ofRows
private theorem box30129_3_gram48_run0_eq : (box30129_3_gram47_left.bind (run row30129Orientation.signs 32 0x85ba42b8b265b194b284765486b2ba826582b062b052603250b150213120321085ba64b942b8b498b265b1942194b28486b2ba8296826582b562b062b0529842603250213120321042b8b49864b5b2652194b28486b26582b56298423120321085baa4b864b842b8b498b2652194b28486b2ba826582b562984242b8b265b28486b2658242b8b265b28486b2658242b8b26586b26582a2b572a5b28486b242b8b284b498a2b5b294984242513120b4982194984242b89852)) = box30129_3_gram48_run0 := by decide +kernel

private def box30129_3_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram48_run0.bind (run row30129Orientation.signs 32 0x85ba42b8b265b194b284765486b2ba826582b062b052603250b150213120321085ba64b942b8b498b265b1942194b28486b2ba8296826582b562b062b0529842603250213120321042b8b49864b5b2652194b28486b26582b56298423120321085baa4b864b842b8b498b2652194b28486b2ba826582b562))).map Grid.toRows)
private def box30129_3_gram48_run32 : Option (Grid 12) := box30129_3_gram48_run32Rows.map Grid.ofRows
private theorem box30129_3_gram48_run32_eq : (box30129_3_gram48_run0.bind (run row30129Orientation.signs 32 0x85ba42b8b265b194b284765486b2ba826582b062b052603250b150213120321085ba64b942b8b498b265b1942194b28486b2ba8296826582b562b062b0529842603250213120321042b8b49864b5b2652194b28486b26582b56298423120321085baa4b864b842b8b498b2652194b28486b2ba826582b562)) = box30129_3_gram48_run32 := by decide +kernel

private def box30129_3_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram48_run32.bind (run row30129Orientation.signs 28 0x85ba42b8b265b194b284765486b2ba826582b062b052603250b150213120321085ba64b942b8b498b265b1942194b28486b2ba8296826582))).map Grid.toRows)
private def box30129_3_gram48_run64 : Option (Grid 12) := box30129_3_gram48_run64Rows.map Grid.ofRows
private theorem box30129_3_gram48_run64_eq : (box30129_3_gram48_run32.bind (run row30129Orientation.signs 28 0x85ba42b8b265b194b284765486b2ba826582b062b052603250b150213120321085ba64b942b8b498b265b1942194b28486b2ba8296826582)) = box30129_3_gram48_run64 := by decide +kernel

private theorem box30129_3_gram48_run : box30129_3_gram47_left.bind (run row30129Orientation.signs 92 0x85ba42b8b265b194b284765486b2ba826582b062b052603250b150213120321085ba64b942b8b498b265b1942194b28486b2ba8296826582b562b062b0529842603250213120321042b8b49864b5b2652194b28486b26582b56298423120321085baa4b864b842b8b498b2652194b28486b2ba826582b562984242b8b265b28486b2658242b8b265b28486b2658242b8b26586b26582a2b572a5b28486b242b8b284b498a2b5b294984242513120b4982194984242b89852) = box30129_3_gram48_run64 :=
  run_from_eq row30129Orientation.signs 32 60 0x85ba42b8b265b194b284765486b2ba826582b062b052603250b150213120321085ba64b942b8b498b265b1942194b28486b2ba8296826582b562b062b0529842603250213120321042b8b49864b5b2652194b28486b26582b56298423120321085baa4b864b842b8b498b2652194b28486b2ba826582b562984242b8b265b28486b2658242b8b265b28486b2658242b8b26586b26582a2b572a5b28486b242b8b284b498a2b5b294984242513120b4982194984242b89852 box30129_3_gram48_run0_eq (run_from_eq row30129Orientation.signs 32 28 0x85ba42b8b265b194b284765486b2ba826582b062b052603250b150213120321085ba64b942b8b498b265b1942194b28486b2ba8296826582b562b062b0529842603250213120321042b8b49864b5b2652194b28486b26582b56298423120321085baa4b864b842b8b498b2652194b28486b2ba826582b562 box30129_3_gram48_run32_eq (box30129_3_gram48_run64_eq))

private def box30129_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram48_run64 0 0 5 8 (-109155417759388) false).map Grid.toRows)
private def box30129_3_gram48_left : Option (Grid 12) := box30129_3_gram48_leftRows.map Grid.ofRows
private theorem box30129_3_gram48_left_eq : splitChild? row30129Orientation.signs box30129_3_gram48_run64 0 0 5 8 (-109155417759388) false = box30129_3_gram48_left := by decide +kernel

private def box30129_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram48_run64 0 0 5 8 (-109155417759388) true).map Grid.toRows)
private def box30129_3_gram48_right : Option (Grid 12) := box30129_3_gram48_rightRows.map Grid.ofRows
private theorem box30129_3_gram48_right_eq : splitChild? row30129Orientation.signs box30129_3_gram48_run64 0 0 5 8 (-109155417759388) true = box30129_3_gram48_right := by decide +kernel

private def box30129_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram48_left.bind (run row30129Orientation.signs 32 0x10b5b065b19450747564605460737063b4624062b05240527642654250b15461645164507230612042b861b864b581b560b5b26572a4b194b284706386b2b1a2ba826582a482b062b052405276426142504250b17230321085ba64b842b8b5a8b49886b564b5a2b560b572a5ba85a285b185b2652194b28486b26582b562b0624062b0529842603250b131203210))).map Grid.toRows)
private def box30129_3_gram49_run0 : Option (Grid 12) := box30129_3_gram49_run0Rows.map Grid.ofRows
private theorem box30129_3_gram49_run0_eq : (box30129_3_gram48_left.bind (run row30129Orientation.signs 32 0x10b5b065b19450747564605460737063b4624062b05240527642654250b15461645164507230612042b861b864b581b560b5b26572a4b194b284706386b2b1a2ba826582a482b062b052405276426142504250b17230321085ba64b842b8b5a8b49886b564b5a2b560b572a5ba85a285b185b2652194b28486b26582b562b0624062b0529842603250b131203210)) = box30129_3_gram49_run0 := by decide +kernel

private def box30129_3_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram49_run0.bind (run row30129Orientation.signs 32 0x10b5b065b19450747564605460737063b4624062b05240527642654250b15461645164507230612042b861b864b581b560b5b26572a4b194b284706386b2b1a2ba826582a482b062b05240527642))).map Grid.toRows)
private def box30129_3_gram49_run32 : Option (Grid 12) := box30129_3_gram49_run32Rows.map Grid.ofRows
private theorem box30129_3_gram49_run32_eq : (box30129_3_gram49_run0.bind (run row30129Orientation.signs 32 0x10b5b065b19450747564605460737063b4624062b05240527642654250b15461645164507230612042b861b864b581b560b5b26572a4b194b284706386b2b1a2ba826582a482b062b05240527642)) = box30129_3_gram49_run32 := by decide +kernel

private def box30129_3_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram49_run32.bind (run row30129Orientation.signs 7 0x10b5b065b1945074756460546073))).map Grid.toRows)
private def box30129_3_gram49_run64 : Option (Grid 12) := box30129_3_gram49_run64Rows.map Grid.ofRows
private theorem box30129_3_gram49_run64_eq : (box30129_3_gram49_run32.bind (run row30129Orientation.signs 7 0x10b5b065b1945074756460546073)) = box30129_3_gram49_run64 := by decide +kernel

private theorem box30129_3_gram49_run : box30129_3_gram48_left.bind (run row30129Orientation.signs 71 0x10b5b065b19450747564605460737063b4624062b05240527642654250b15461645164507230612042b861b864b581b560b5b26572a4b194b284706386b2b1a2ba826582a482b062b052405276426142504250b17230321085ba64b842b8b5a8b49886b564b5a2b560b572a5ba85a285b185b2652194b28486b26582b562b0624062b0529842603250b131203210) = box30129_3_gram49_run64 :=
  run_from_eq row30129Orientation.signs 32 39 0x10b5b065b19450747564605460737063b4624062b05240527642654250b15461645164507230612042b861b864b581b560b5b26572a4b194b284706386b2b1a2ba826582a482b062b052405276426142504250b17230321085ba64b842b8b5a8b49886b564b5a2b560b572a5ba85a285b185b2652194b28486b26582b562b0624062b0529842603250b131203210 box30129_3_gram49_run0_eq (run_from_eq row30129Orientation.signs 32 7 0x10b5b065b19450747564605460737063b4624062b05240527642654250b15461645164507230612042b861b864b581b560b5b26572a4b194b284706386b2b1a2ba826582a482b062b05240527642 box30129_3_gram49_run32_eq (box30129_3_gram49_run64_eq))

def box30129_3_gram49 : Tree 12 := .close 71 0x10b5b065b19450747564605460737063b4624062b05240527642654250b15461645164507230612042b861b864b581b560b5b26572a4b194b284706386b2b1a2ba826582a482b062b052405276426142504250b17230321085ba64b842b8b5a8b49886b564b5a2b560b572a5ba85a285b185b2652194b28486b26582b562b0624062b0529842603250b131203210
private theorem box30129_3_gram49_checked : box30129_3_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram49_run (by decide +kernel)

private def box30129_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram48_right.bind (run row30129Orientation.signs 32 0x70955074756470634062905240527642904250b15461645164507230612061baa6b564b560b5ba8572a4b1947254706350b2b1a26582b482a482b562b0624062b05260524052614250b142b864b5a285b185b2652194b28486b26582b562b0628152b052603250b13210))).map Grid.toRows)
private def box30129_3_gram50_run0 : Option (Grid 12) := box30129_3_gram50_run0Rows.map Grid.ofRows
private theorem box30129_3_gram50_run0_eq : (box30129_3_gram48_right.bind (run row30129Orientation.signs 32 0x70955074756470634062905240527642904250b15461645164507230612061baa6b564b560b5ba8572a4b1947254706350b2b1a26582b482a482b562b0624062b05260524052614250b142b864b5a285b185b2652194b28486b26582b562b0628152b052603250b13210)) = box30129_3_gram50_run0 := by decide +kernel

private def box30129_3_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram50_run0.bind (run row30129Orientation.signs 21 0x70955074756470634062905240527642904250b15461645164507230612061baa6b564b560b5ba8572a4))).map Grid.toRows)
private def box30129_3_gram50_run32 : Option (Grid 12) := box30129_3_gram50_run32Rows.map Grid.ofRows
private theorem box30129_3_gram50_run32_eq : (box30129_3_gram50_run0.bind (run row30129Orientation.signs 21 0x70955074756470634062905240527642904250b15461645164507230612061baa6b564b560b5ba8572a4)) = box30129_3_gram50_run32 := by decide +kernel

private theorem box30129_3_gram50_run : box30129_3_gram48_right.bind (run row30129Orientation.signs 53 0x70955074756470634062905240527642904250b15461645164507230612061baa6b564b560b5ba8572a4b1947254706350b2b1a26582b482a482b562b0624062b05260524052614250b142b864b5a285b185b2652194b28486b26582b562b0628152b052603250b13210) = box30129_3_gram50_run32 :=
  run_from_eq row30129Orientation.signs 32 21 0x70955074756470634062905240527642904250b15461645164507230612061baa6b564b560b5ba8572a4b1947254706350b2b1a26582b482a482b562b0624062b05260524052614250b142b864b5a285b185b2652194b28486b26582b562b0628152b052603250b13210 box30129_3_gram50_run0_eq (box30129_3_gram50_run32_eq)

def box30129_3_gram50 : Tree 12 := .close 53 0x70955074756470634062905240527642904250b15461645164507230612061baa6b564b560b5ba8572a4b1947254706350b2b1a26582b482a482b562b0624062b05260524052614250b142b864b5a285b185b2652194b28486b26582b562b0628152b052603250b13210
private theorem box30129_3_gram50_checked : box30129_3_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram50_run (by decide +kernel)

def box30129_3_gram48 : Tree 12 := .split 92 0x85ba42b8b265b194b284765486b2ba826582b062b052603250b150213120321085ba64b942b8b498b265b1942194b28486b2ba8296826582b562b062b0529842603250213120321042b8b49864b5b2652194b28486b26582b56298423120321085baa4b864b842b8b498b2652194b28486b2ba826582b562984242b8b265b28486b2658242b8b265b28486b2658242b8b26586b26582a2b572a5b28486b242b8b284b498a2b5b294984242513120b4982194984242b89852 5 8 (-109155417759388) box30129_3_gram49 box30129_3_gram50
private theorem box30129_3_gram48_checked : box30129_3_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram47_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram48_run box30129_3_gram48_left_eq box30129_3_gram48_right_eq box30129_3_gram49_checked box30129_3_gram50_checked

private def box30129_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram47_right.bind (run row30129Orientation.signs 19 0x4251542142b8b29882b598b42194b2849842425142b8b49882b52194b284984242b8b2a5a285))).map Grid.toRows)
private def box30129_3_gram51_run0 : Option (Grid 12) := box30129_3_gram51_run0Rows.map Grid.ofRows
private theorem box30129_3_gram51_run0_eq : (box30129_3_gram47_right.bind (run row30129Orientation.signs 19 0x4251542142b8b29882b598b42194b2849842425142b8b49882b52194b284984242b8b2a5a285)) = box30129_3_gram51_run0 := by decide +kernel

private theorem box30129_3_gram51_run : box30129_3_gram47_right.bind (run row30129Orientation.signs 19 0x4251542142b8b29882b598b42194b2849842425142b8b49882b52194b284984242b8b2a5a285) = box30129_3_gram51_run0 :=
  box30129_3_gram51_run0_eq

def box30129_3_gram51 : Tree 12 := .close 19 0x4251542142b8b29882b598b42194b2849842425142b8b49882b52194b284984242b8b2a5a285
private theorem box30129_3_gram51_checked : box30129_3_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram51_run (by decide +kernel)

def box30129_3_gram47 : Tree 12 := .split 17 0x4251b2a5a2852194425185ba42b8b2a5ba85a28585ba21a5ba85b485a28575949154 2 8 (-90287821381417) box30129_3_gram48 box30129_3_gram51
private theorem box30129_3_gram47_checked : box30129_3_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram43_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram47_run box30129_3_gram47_left_eq box30129_3_gram47_right_eq box30129_3_gram48_checked box30129_3_gram51_checked

def box30129_3_gram43 : Tree 12 := .split 5 0x85baba8585baba8586b5 4 5 (67434296973385) box30129_3_gram44 box30129_3_gram47
private theorem box30129_3_gram43_checked : box30129_3_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram42_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram43_run box30129_3_gram43_left_eq box30129_3_gram43_right_eq box30129_3_gram44_checked box30129_3_gram47_checked

private theorem box30129_3_gram52_run : box30129_3_gram42_right.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram42_right :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram42_right

private def box30129_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram42_right 0 0 4 5 (67434296973385) false).map Grid.toRows)
private def box30129_3_gram52_left : Option (Grid 12) := box30129_3_gram52_leftRows.map Grid.ofRows
private theorem box30129_3_gram52_left_eq : splitChild? row30129Orientation.signs box30129_3_gram42_right 0 0 4 5 (67434296973385) false = box30129_3_gram52_left := by decide +kernel

private def box30129_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram42_right 0 0 4 5 (67434296973385) true).map Grid.toRows)
private def box30129_3_gram52_right : Option (Grid 12) := box30129_3_gram52_rightRows.map Grid.ofRows
private theorem box30129_3_gram52_right_eq : splitChild? row30129Orientation.signs box30129_3_gram42_right 0 0 4 5 (67434296973385) true = box30129_3_gram52_right := by decide +kernel

private def box30129_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram52_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754))).map Grid.toRows)
private def box30129_3_gram53_run0 : Option (Grid 12) := box30129_3_gram53_run0Rows.map Grid.ofRows
private theorem box30129_3_gram53_run0_eq : (box30129_3_gram52_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754)) = box30129_3_gram53_run0 := by decide +kernel

private theorem box30129_3_gram53_run : box30129_3_gram52_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754) = box30129_3_gram53_run0 :=
  box30129_3_gram53_run0_eq

def box30129_3_gram53 : Tree 12 := .close 9 0xb784b754875474b954b9b495b4857594b754
private theorem box30129_3_gram53_checked : box30129_3_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram53_run (by decide +kernel)

private def box30129_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram52_right.bind (run row30129Orientation.signs 2 0xb4959154))).map Grid.toRows)
private def box30129_3_gram54_run0 : Option (Grid 12) := box30129_3_gram54_run0Rows.map Grid.ofRows
private theorem box30129_3_gram54_run0_eq : (box30129_3_gram52_right.bind (run row30129Orientation.signs 2 0xb4959154)) = box30129_3_gram54_run0 := by decide +kernel

private theorem box30129_3_gram54_run : box30129_3_gram52_right.bind (run row30129Orientation.signs 2 0xb4959154) = box30129_3_gram54_run0 :=
  box30129_3_gram54_run0_eq

private def box30129_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram54_run0 0 0 2 8 (-90287821381417) false).map Grid.toRows)
private def box30129_3_gram54_left : Option (Grid 12) := box30129_3_gram54_leftRows.map Grid.ofRows
private theorem box30129_3_gram54_left_eq : splitChild? row30129Orientation.signs box30129_3_gram54_run0 0 0 2 8 (-90287821381417) false = box30129_3_gram54_left := by decide +kernel

private def box30129_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram54_run0 0 0 2 8 (-90287821381417) true).map Grid.toRows)
private def box30129_3_gram54_right : Option (Grid 12) := box30129_3_gram54_rightRows.map Grid.ofRows
private theorem box30129_3_gram54_right_eq : splitChild? row30129Orientation.signs box30129_3_gram54_run0 0 0 2 8 (-90287821381417) true = box30129_3_gram54_right := by decide +kernel

private def box30129_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram54_left.bind (run row30129Orientation.signs 13 0x425186b521946582425142b886b5658286b5b285b26565828652))).map Grid.toRows)
private def box30129_3_gram55_run0 : Option (Grid 12) := box30129_3_gram55_run0Rows.map Grid.ofRows
private theorem box30129_3_gram55_run0_eq : (box30129_3_gram54_left.bind (run row30129Orientation.signs 13 0x425186b521946582425142b886b5658286b5b285b26565828652)) = box30129_3_gram55_run0 := by decide +kernel

private theorem box30129_3_gram55_run : box30129_3_gram54_left.bind (run row30129Orientation.signs 13 0x425186b521946582425142b886b5658286b5b285b26565828652) = box30129_3_gram55_run0 :=
  box30129_3_gram55_run0_eq

private def box30129_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram55_run0 0 0 5 8 (-48612783411230) false).map Grid.toRows)
private def box30129_3_gram55_left : Option (Grid 12) := box30129_3_gram55_leftRows.map Grid.ofRows
private theorem box30129_3_gram55_left_eq : splitChild? row30129Orientation.signs box30129_3_gram55_run0 0 0 5 8 (-48612783411230) false = box30129_3_gram55_left := by decide +kernel

private def box30129_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram55_run0 0 0 5 8 (-48612783411230) true).map Grid.toRows)
private def box30129_3_gram55_right : Option (Grid 12) := box30129_3_gram55_rightRows.map Grid.ofRows
private theorem box30129_3_gram55_right_eq : splitChild? row30129Orientation.signs box30129_3_gram55_run0 0 0 5 8 (-48612783411230) true = box30129_3_gram55_right := by decide +kernel

private def box30129_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram55_left.bind (run row30129Orientation.signs 15 0x615261426485219486b5658242b886b564b5b265658264b886b5b4856582))).map Grid.toRows)
private def box30129_3_gram56_run0 : Option (Grid 12) := box30129_3_gram56_run0Rows.map Grid.ofRows
private theorem box30129_3_gram56_run0_eq : (box30129_3_gram55_left.bind (run row30129Orientation.signs 15 0x615261426485219486b5658242b886b564b5b265658264b886b5b4856582)) = box30129_3_gram56_run0 := by decide +kernel

private theorem box30129_3_gram56_run : box30129_3_gram55_left.bind (run row30129Orientation.signs 15 0x615261426485219486b5658242b886b564b5b265658264b886b5b4856582) = box30129_3_gram56_run0 :=
  box30129_3_gram56_run0_eq

private def box30129_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram56_run0 0 0 4 5 (90406185272195) false).map Grid.toRows)
private def box30129_3_gram56_left : Option (Grid 12) := box30129_3_gram56_leftRows.map Grid.ofRows
private theorem box30129_3_gram56_left_eq : splitChild? row30129Orientation.signs box30129_3_gram56_run0 0 0 4 5 (90406185272195) false = box30129_3_gram56_left := by decide +kernel

private def box30129_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram56_run0 0 0 4 5 (90406185272195) true).map Grid.toRows)
private def box30129_3_gram56_right : Option (Grid 12) := box30129_3_gram56_rightRows.map Grid.ofRows
private theorem box30129_3_gram56_right_eq : splitChild? row30129Orientation.signs box30129_3_gram56_run0 0 0 4 5 (90406185272195) true = box30129_3_gram56_right := by decide +kernel

private def box30129_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram56_left.bind (run row30129Orientation.signs 2 0x42854251))).map Grid.toRows)
private def box30129_3_gram57_run0 : Option (Grid 12) := box30129_3_gram57_run0Rows.map Grid.ofRows
private theorem box30129_3_gram57_run0_eq : (box30129_3_gram56_left.bind (run row30129Orientation.signs 2 0x42854251)) = box30129_3_gram57_run0 := by decide +kernel

private theorem box30129_3_gram57_run : box30129_3_gram56_left.bind (run row30129Orientation.signs 2 0x42854251) = box30129_3_gram57_run0 :=
  box30129_3_gram57_run0_eq

def box30129_3_gram57 : Tree 12 := .close 2 0x42854251
private theorem box30129_3_gram57_checked : box30129_3_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram56_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram57_run (by decide +kernel)

private def box30129_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram56_right.bind (run row30129Orientation.signs 4 0x8652654264514251))).map Grid.toRows)
private def box30129_3_gram58_run0 : Option (Grid 12) := box30129_3_gram58_run0Rows.map Grid.ofRows
private theorem box30129_3_gram58_run0_eq : (box30129_3_gram56_right.bind (run row30129Orientation.signs 4 0x8652654264514251)) = box30129_3_gram58_run0 := by decide +kernel

private theorem box30129_3_gram58_run : box30129_3_gram56_right.bind (run row30129Orientation.signs 4 0x8652654264514251) = box30129_3_gram58_run0 :=
  box30129_3_gram58_run0_eq

def box30129_3_gram58 : Tree 12 := .close 4 0x8652654264514251
private theorem box30129_3_gram58_checked : box30129_3_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram56_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram58_run (by decide +kernel)

def box30129_3_gram56 : Tree 12 := .split 15 0x615261426485219486b5658242b886b564b5b265658264b886b5b4856582 4 5 (90406185272195) box30129_3_gram57 box30129_3_gram58
private theorem box30129_3_gram56_checked : box30129_3_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram55_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram56_run box30129_3_gram56_left_eq box30129_3_gram56_right_eq box30129_3_gram57_checked box30129_3_gram58_checked

private def box30129_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram55_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_3_gram59_run0 : Option (Grid 12) := box30129_3_gram59_run0Rows.map Grid.ofRows
private theorem box30129_3_gram59_run0_eq : (box30129_3_gram55_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_3_gram59_run0 := by decide +kernel

private theorem box30129_3_gram59_run : box30129_3_gram55_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_3_gram59_run0 :=
  box30129_3_gram59_run0_eq

def box30129_3_gram59 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_3_gram59_checked : box30129_3_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram59_run (by decide +kernel)

def box30129_3_gram55 : Tree 12 := .split 13 0x425186b521946582425142b886b5658286b5b285b26565828652 5 8 (-48612783411230) box30129_3_gram56 box30129_3_gram59
private theorem box30129_3_gram55_checked : box30129_3_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram55_run box30129_3_gram55_left_eq box30129_3_gram55_right_eq box30129_3_gram56_checked box30129_3_gram59_checked

private def box30129_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram54_right.bind (run row30129Orientation.signs 29 0xb49898b49842425154b842b8b498b26565829842425142b886b5b26521946582425142b886b5b26521946582425142b886b5658286b5b2856582))).map Grid.toRows)
private def box30129_3_gram60_run0 : Option (Grid 12) := box30129_3_gram60_run0Rows.map Grid.ofRows
private theorem box30129_3_gram60_run0_eq : (box30129_3_gram54_right.bind (run row30129Orientation.signs 29 0xb49898b49842425154b842b8b498b26565829842425142b886b5b26521946582425142b886b5b26521946582425142b886b5658286b5b2856582)) = box30129_3_gram60_run0 := by decide +kernel

private theorem box30129_3_gram60_run : box30129_3_gram54_right.bind (run row30129Orientation.signs 29 0xb49898b49842425154b842b8b498b26565829842425142b886b5b26521946582425142b886b5b26521946582425142b886b5658286b5b2856582) = box30129_3_gram60_run0 :=
  box30129_3_gram60_run0_eq

def box30129_3_gram60 : Tree 12 := .close 29 0xb49898b49842425154b842b8b498b26565829842425142b886b5b26521946582425142b886b5b26521946582425142b886b5658286b5b2856582
private theorem box30129_3_gram60_checked : box30129_3_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram54_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram60_run (by decide +kernel)

def box30129_3_gram54 : Tree 12 := .split 2 0xb4959154 2 8 (-90287821381417) box30129_3_gram55 box30129_3_gram60
private theorem box30129_3_gram54_checked : box30129_3_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram52_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram54_run box30129_3_gram54_left_eq box30129_3_gram54_right_eq box30129_3_gram55_checked box30129_3_gram60_checked

def box30129_3_gram52 : Tree 12 := .split 0 0x0 4 5 (67434296973385) box30129_3_gram53 box30129_3_gram54
private theorem box30129_3_gram52_checked : box30129_3_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram42_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram52_run box30129_3_gram52_left_eq box30129_3_gram52_right_eq box30129_3_gram53_checked box30129_3_gram54_checked

def box30129_3_gram42 : Tree 12 := .split 0 0x0 5 8 (-80397301665817) box30129_3_gram43 box30129_3_gram52
theorem box30129_3_gram42_checked : box30129_3_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram42_run box30129_3_gram42_left_eq box30129_3_gram42_right_eq box30129_3_gram43_checked box30129_3_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
