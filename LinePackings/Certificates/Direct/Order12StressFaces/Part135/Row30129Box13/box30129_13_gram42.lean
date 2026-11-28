module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

/-! # Gram checks for row 30129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_13_gram42_run : box30129_13_gram24_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram24_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram24_right

private def box30129_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram24_right 0 0 5 8 (-112154747085334) false).map Grid.toRows)
private def box30129_13_gram42_left : Option (Grid 12) := box30129_13_gram42_leftRows.map Grid.ofRows
private theorem box30129_13_gram42_left_eq : splitChild? row30129Orientation.signs box30129_13_gram24_right 0 0 5 8 (-112154747085334) false = box30129_13_gram42_left := by decide +kernel

private def box30129_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram24_right 0 0 5 8 (-112154747085334) true).map Grid.toRows)
private def box30129_13_gram42_right : Option (Grid 12) := box30129_13_gram42_rightRows.map Grid.ofRows
private theorem box30129_13_gram42_right_eq : splitChild? row30129Orientation.signs box30129_13_gram24_right 0 0 5 8 (-112154747085334) true = box30129_13_gram42_right := by decide +kernel

private def box30129_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram42_left.bind (run row30129Orientation.signs 32 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b561b521b572a57195ba85a285b26572646582b0626152764260326451b25142513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265658250213120321085ba86b521b5ba85b265658261526451b251312085ba54b861b821b8b2a8759886b581b561b5ba85a285b26598b4b194658285bab5a8ba85b485b185))).map Grid.toRows)
private def box30129_13_gram43_run0 : Option (Grid 12) := box30129_13_gram43_run0Rows.map Grid.ofRows
private theorem box30129_13_gram43_run0_eq : (box30129_13_gram42_left.bind (run row30129Orientation.signs 32 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b561b521b572a57195ba85a285b26572646582b0626152764260326451b25142513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265658250213120321085ba86b521b5ba85b265658261526451b251312085ba54b861b821b8b2a8759886b581b561b5ba85a285b26598b4b194658285bab5a8ba85b485b185)) = box30129_13_gram43_run0 := by decide +kernel

private def box30129_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram43_run0.bind (run row30129Orientation.signs 32 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b561b521b572a57195ba85a285b26572646582b0626152764260326451b25142513120321085ba54b842b8729898b586b564b521b572a5ba85a285b26565825021))).map Grid.toRows)
private def box30129_13_gram43_run32 : Option (Grid 12) := box30129_13_gram43_run32Rows.map Grid.ofRows
private theorem box30129_13_gram43_run32_eq : (box30129_13_gram43_run0.bind (run row30129Orientation.signs 32 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b561b521b572a57195ba85a285b26572646582b0626152764260326451b25142513120321085ba54b842b8729898b586b564b521b572a5ba85a285b26565825021)) = box30129_13_gram43_run32 := by decide +kernel

private def box30129_13_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram43_run32.bind (run row30129Orientation.signs 32 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b5))).map Grid.toRows)
private def box30129_13_gram43_run64 : Option (Grid 12) := box30129_13_gram43_run64Rows.map Grid.ofRows
private theorem box30129_13_gram43_run64_eq : (box30129_13_gram43_run32.bind (run row30129Orientation.signs 32 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b5)) = box30129_13_gram43_run64 := by decide +kernel

private def box30129_13_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram43_run64.bind (run row30129Orientation.signs 7 0x607360b27642b0a1a0716451b251))).map Grid.toRows)
private def box30129_13_gram43_run96 : Option (Grid 12) := box30129_13_gram43_run96Rows.map Grid.ofRows
private theorem box30129_13_gram43_run96_eq : (box30129_13_gram43_run64.bind (run row30129Orientation.signs 7 0x607360b27642b0a1a0716451b251)) = box30129_13_gram43_run96 := by decide +kernel

private theorem box30129_13_gram43_run : box30129_13_gram42_left.bind (run row30129Orientation.signs 103 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b561b521b572a57195ba85a285b26572646582b0626152764260326451b25142513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265658250213120321085ba86b521b5ba85b265658261526451b251312085ba54b861b821b8b2a8759886b581b561b5ba85a285b26598b4b194658285bab5a8ba85b485b185) = box30129_13_gram43_run96 :=
  run_from_eq row30129Orientation.signs 32 71 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b561b521b572a57195ba85a285b26572646582b0626152764260326451b25142513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265658250213120321085ba86b521b5ba85b265658261526451b251312085ba54b861b821b8b2a8759886b581b561b5ba85a285b26598b4b194658285bab5a8ba85b485b185 box30129_13_gram43_run0_eq (run_from_eq row30129Orientation.signs 32 39 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b561b521b572a57195ba85a285b26572646582b0626152764260326451b25142513120321085ba54b842b8729898b586b564b521b572a5ba85a285b26565825021 box30129_13_gram43_run32_eq (run_from_eq row30129Orientation.signs 32 7 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b5 box30129_13_gram43_run64_eq (box30129_13_gram43_run96_eq)))

def box30129_13_gram43 : Tree 12 := .close 103 0x607360b27642b0a1a0716451b251704171206120721042b864b5a1b521b560b540b572a5ba85a285b2657163706350b26582b0626152b0526052764250b16451b251425185ba54b842b886b564b561b521b572a57195ba85a285b26572646582b0626152764260326451b25142513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265658250213120321085ba86b521b5ba85b265658261526451b251312085ba54b861b821b8b2a8759886b581b561b5ba85a285b26598b4b194658285bab5a8ba85b485b185
private theorem box30129_13_gram43_checked : box30129_13_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram43_run (by decide +kernel)

private def box30129_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram42_right.bind (run row30129Orientation.signs 3 0xba85b1858652))).map Grid.toRows)
private def box30129_13_gram44_run0 : Option (Grid 12) := box30129_13_gram44_run0Rows.map Grid.ofRows
private theorem box30129_13_gram44_run0_eq : (box30129_13_gram42_right.bind (run row30129Orientation.signs 3 0xba85b1858652)) = box30129_13_gram44_run0 := by decide +kernel

private theorem box30129_13_gram44_run : box30129_13_gram42_right.bind (run row30129Orientation.signs 3 0xba85b1858652) = box30129_13_gram44_run0 :=
  box30129_13_gram44_run0_eq

private def box30129_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram44_run0 0 0 4 5 (95829129543431) false).map Grid.toRows)
private def box30129_13_gram44_left : Option (Grid 12) := box30129_13_gram44_leftRows.map Grid.ofRows
private theorem box30129_13_gram44_left_eq : splitChild? row30129Orientation.signs box30129_13_gram44_run0 0 0 4 5 (95829129543431) false = box30129_13_gram44_left := by decide +kernel

private def box30129_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram44_run0 0 0 4 5 (95829129543431) true).map Grid.toRows)
private def box30129_13_gram44_right : Option (Grid 12) := box30129_13_gram44_rightRows.map Grid.ofRows
private theorem box30129_13_gram44_right_eq : splitChild? row30129Orientation.signs box30129_13_gram44_run0 0 0 4 5 (95829129543431) true = box30129_13_gram44_right := by decide +kernel

private theorem box30129_13_gram45_run : box30129_13_gram44_left.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram44_left :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram44_left

private def box30129_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram44_left 0 0 2 8 (-157242713269558) false).map Grid.toRows)
private def box30129_13_gram45_left : Option (Grid 12) := box30129_13_gram45_leftRows.map Grid.ofRows
private theorem box30129_13_gram45_left_eq : splitChild? row30129Orientation.signs box30129_13_gram44_left 0 0 2 8 (-157242713269558) false = box30129_13_gram45_left := by decide +kernel

private def box30129_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram44_left 0 0 2 8 (-157242713269558) true).map Grid.toRows)
private def box30129_13_gram45_right : Option (Grid 12) := box30129_13_gram45_rightRows.map Grid.ofRows
private theorem box30129_13_gram45_right_eq : splitChild? row30129Orientation.signs box30129_13_gram44_left 0 0 2 8 (-157242713269558) true = box30129_13_gram45_right := by decide +kernel

private def box30129_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram45_left.bind (run row30129Orientation.signs 9 0x215442512194a68242b8b2a8a285b2656582))).map Grid.toRows)
private def box30129_13_gram46_run0 : Option (Grid 12) := box30129_13_gram46_run0Rows.map Grid.ofRows
private theorem box30129_13_gram46_run0_eq : (box30129_13_gram45_left.bind (run row30129Orientation.signs 9 0x215442512194a68242b8b2a8a285b2656582)) = box30129_13_gram46_run0 := by decide +kernel

private theorem box30129_13_gram46_run : box30129_13_gram45_left.bind (run row30129Orientation.signs 9 0x215442512194a68242b8b2a8a285b2656582) = box30129_13_gram46_run0 :=
  box30129_13_gram46_run0_eq

private def box30129_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram46_run0 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram46_left : Option (Grid 12) := box30129_13_gram46_leftRows.map Grid.ofRows
private theorem box30129_13_gram46_left_eq : splitChild? row30129Orientation.signs box30129_13_gram46_run0 0 0 5 8 (-99360185795851) false = box30129_13_gram46_left := by decide +kernel

private def box30129_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram46_run0 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram46_right : Option (Grid 12) := box30129_13_gram46_rightRows.map Grid.ofRows
private theorem box30129_13_gram46_right_eq : splitChild? row30129Orientation.signs box30129_13_gram46_run0 0 0 5 8 (-99360185795851) true = box30129_13_gram46_right := by decide +kernel

private def box30129_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram46_left.bind (run row30129Orientation.signs 32 0x81b0b1808170875075207210508771957085b0547063b06280628052605287a150615041712071a475646054607370636582406276424081645172646054406261528052605240816451502164b842b886b561b576a572a57195a465b265a16581657564215465828652615280526451502164b842b886b561b5a685b265658286b5b19421546582615261baa6b842b8b5a8b2a886b5ba85b485a285b185b265658286526152))).map Grid.toRows)
private def box30129_13_gram47_run0 : Option (Grid 12) := box30129_13_gram47_run0Rows.map Grid.ofRows
private theorem box30129_13_gram47_run0_eq : (box30129_13_gram46_left.bind (run row30129Orientation.signs 32 0x81b0b1808170875075207210508771957085b0547063b06280628052605287a150615041712071a475646054607370636582406276424081645172646054406261528052605240816451502164b842b886b561b576a572a57195a465b265a16581657564215465828652615280526451502164b842b886b561b5a685b265658286b5b19421546582615261baa6b842b8b5a8b2a886b5ba85b485a285b185b265658286526152)) = box30129_13_gram47_run0 := by decide +kernel

private def box30129_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram47_run0.bind (run row30129Orientation.signs 32 0x81b0b1808170875075207210508771957085b0547063b06280628052605287a150615041712071a475646054607370636582406276424081645172646054406261528052605240816451502164b842b886b561b576a572a57195a465b265a165816575642154))).map Grid.toRows)
private def box30129_13_gram47_run32 : Option (Grid 12) := box30129_13_gram47_run32Rows.map Grid.ofRows
private theorem box30129_13_gram47_run32_eq : (box30129_13_gram47_run0.bind (run row30129Orientation.signs 32 0x81b0b1808170875075207210508771957085b0547063b06280628052605287a150615041712071a475646054607370636582406276424081645172646054406261528052605240816451502164b842b886b561b576a572a57195a465b265a165816575642154)) = box30129_13_gram47_run32 := by decide +kernel

private def box30129_13_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram47_run32.bind (run row30129Orientation.signs 19 0x81b0b1808170875075207210508771957085b0547063b06280628052605287a1506150417120))).map Grid.toRows)
private def box30129_13_gram47_run64 : Option (Grid 12) := box30129_13_gram47_run64Rows.map Grid.ofRows
private theorem box30129_13_gram47_run64_eq : (box30129_13_gram47_run32.bind (run row30129Orientation.signs 19 0x81b0b1808170875075207210508771957085b0547063b06280628052605287a1506150417120)) = box30129_13_gram47_run64 := by decide +kernel

private theorem box30129_13_gram47_run : box30129_13_gram46_left.bind (run row30129Orientation.signs 83 0x81b0b1808170875075207210508771957085b0547063b06280628052605287a150615041712071a475646054607370636582406276424081645172646054406261528052605240816451502164b842b886b561b576a572a57195a465b265a16581657564215465828652615280526451502164b842b886b561b5a685b265658286b5b19421546582615261baa6b842b8b5a8b2a886b5ba85b485a285b185b265658286526152) = box30129_13_gram47_run64 :=
  run_from_eq row30129Orientation.signs 32 51 0x81b0b1808170875075207210508771957085b0547063b06280628052605287a150615041712071a475646054607370636582406276424081645172646054406261528052605240816451502164b842b886b561b576a572a57195a465b265a16581657564215465828652615280526451502164b842b886b561b5a685b265658286b5b19421546582615261baa6b842b8b5a8b2a886b5ba85b485a285b185b265658286526152 box30129_13_gram47_run0_eq (run_from_eq row30129Orientation.signs 32 19 0x81b0b1808170875075207210508771957085b0547063b06280628052605287a150615041712071a475646054607370636582406276424081645172646054406261528052605240816451502164b842b886b561b576a572a57195a465b265a165816575642154 box30129_13_gram47_run32_eq (box30129_13_gram47_run64_eq))

def box30129_13_gram47 : Tree 12 := .close 83 0x81b0b1808170875075207210508771957085b0547063b06280628052605287a150615041712071a475646054607370636582406276424081645172646054406261528052605240816451502164b842b886b561b576a572a57195a465b265a16581657564215465828652615280526451502164b842b886b561b5a685b265658286b5b19421546582615261baa6b842b8b5a8b2a886b5ba85b485a285b185b265658286526152
private theorem box30129_13_gram47_checked : box30129_13_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram47_run (by decide +kernel)

private def box30129_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram46_right.bind (run row30129Orientation.signs 32 0x64b842b8b28686b572647654658286526152645164b842b8b28686b572a575a4a485b465a4656582865261526451a6b864b886b565828652615286b5a682658261baa6b8b2a886b5ba85a685a285658286526152))).map Grid.toRows)
private def box30129_13_gram48_run0 : Option (Grid 12) := box30129_13_gram48_run0Rows.map Grid.ofRows
private theorem box30129_13_gram48_run0_eq : (box30129_13_gram46_right.bind (run row30129Orientation.signs 32 0x64b842b8b28686b572647654658286526152645164b842b8b28686b572a575a4a485b465a4656582865261526451a6b864b886b565828652615286b5a682658261baa6b8b2a886b5ba85a685a285658286526152)) = box30129_13_gram48_run0 := by decide +kernel

private def box30129_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram48_run0.bind (run row30129Orientation.signs 10 0x64b842b8b28686b5726476546582865261526451))).map Grid.toRows)
private def box30129_13_gram48_run32 : Option (Grid 12) := box30129_13_gram48_run32Rows.map Grid.ofRows
private theorem box30129_13_gram48_run32_eq : (box30129_13_gram48_run0.bind (run row30129Orientation.signs 10 0x64b842b8b28686b5726476546582865261526451)) = box30129_13_gram48_run32 := by decide +kernel

private theorem box30129_13_gram48_run : box30129_13_gram46_right.bind (run row30129Orientation.signs 42 0x64b842b8b28686b572647654658286526152645164b842b8b28686b572a575a4a485b465a4656582865261526451a6b864b886b565828652615286b5a682658261baa6b8b2a886b5ba85a685a285658286526152) = box30129_13_gram48_run32 :=
  run_from_eq row30129Orientation.signs 32 10 0x64b842b8b28686b572647654658286526152645164b842b8b28686b572a575a4a485b465a4656582865261526451a6b864b886b565828652615286b5a682658261baa6b8b2a886b5ba85a685a285658286526152 box30129_13_gram48_run0_eq (box30129_13_gram48_run32_eq)

private def box30129_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram48_run32 0 0 4 5 (85138234976537) false).map Grid.toRows)
private def box30129_13_gram48_left : Option (Grid 12) := box30129_13_gram48_leftRows.map Grid.ofRows
private theorem box30129_13_gram48_left_eq : splitChild? row30129Orientation.signs box30129_13_gram48_run32 0 0 4 5 (85138234976537) false = box30129_13_gram48_left := by decide +kernel

private def box30129_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram48_run32 0 0 4 5 (85138234976537) true).map Grid.toRows)
private def box30129_13_gram48_right : Option (Grid 12) := box30129_13_gram48_rightRows.map Grid.ofRows
private theorem box30129_13_gram48_right_eq : splitChild? row30129Orientation.signs box30129_13_gram48_run32 0 0 4 5 (85138234976537) true = box30129_13_gram48_right := by decide +kernel

private def box30129_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram48_left.bind (run row30129Orientation.signs 18 0x74107085706380624062805260525061502187a5719575a421546073a485428576546154))).map Grid.toRows)
private def box30129_13_gram49_run0 : Option (Grid 12) := box30129_13_gram49_run0Rows.map Grid.ofRows
private theorem box30129_13_gram49_run0_eq : (box30129_13_gram48_left.bind (run row30129Orientation.signs 18 0x74107085706380624062805260525061502187a5719575a421546073a485428576546154)) = box30129_13_gram49_run0 := by decide +kernel

private theorem box30129_13_gram49_run : box30129_13_gram48_left.bind (run row30129Orientation.signs 18 0x74107085706380624062805260525061502187a5719575a421546073a485428576546154) = box30129_13_gram49_run0 :=
  box30129_13_gram49_run0_eq

def box30129_13_gram49 : Tree 12 := .close 18 0x74107085706380624062805260525061502187a5719575a421546073a485428576546154
private theorem box30129_13_gram49_checked : box30129_13_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram49_run (by decide +kernel)

private def box30129_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram48_right.bind (run row30129Orientation.signs 17 0x721072a5719575a471a47063605250615021a4859154615421546073764264514251))).map Grid.toRows)
private def box30129_13_gram50_run0 : Option (Grid 12) := box30129_13_gram50_run0Rows.map Grid.ofRows
private theorem box30129_13_gram50_run0_eq : (box30129_13_gram48_right.bind (run row30129Orientation.signs 17 0x721072a5719575a471a47063605250615021a4859154615421546073764264514251)) = box30129_13_gram50_run0 := by decide +kernel

private theorem box30129_13_gram50_run : box30129_13_gram48_right.bind (run row30129Orientation.signs 17 0x721072a5719575a471a47063605250615021a4859154615421546073764264514251) = box30129_13_gram50_run0 :=
  box30129_13_gram50_run0_eq

def box30129_13_gram50 : Tree 12 := .close 17 0x721072a5719575a471a47063605250615021a4859154615421546073764264514251
private theorem box30129_13_gram50_checked : box30129_13_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram50_run (by decide +kernel)

def box30129_13_gram48 : Tree 12 := .split 42 0x64b842b8b28686b572647654658286526152645164b842b8b28686b572a575a4a485b465a4656582865261526451a6b864b886b565828652615286b5a682658261baa6b8b2a886b5ba85a685a285658286526152 4 5 (85138234976537) box30129_13_gram49 box30129_13_gram50
private theorem box30129_13_gram48_checked : box30129_13_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram48_run box30129_13_gram48_left_eq box30129_13_gram48_right_eq box30129_13_gram49_checked box30129_13_gram50_checked

def box30129_13_gram46 : Tree 12 := .split 9 0x215442512194a68242b8b2a8a285b2656582 5 8 (-99360185795851) box30129_13_gram47 box30129_13_gram48
private theorem box30129_13_gram46_checked : box30129_13_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram46_run box30129_13_gram46_left_eq box30129_13_gram46_right_eq box30129_13_gram47_checked box30129_13_gram48_checked

private def box30129_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram45_right.bind (run row30129Orientation.signs 27 0x42b8215486b5b265b2946582312042b8b29442b886b5b265b2946582425142b886b5b2652194a682658242b8b2a886b5a285b2656582))).map Grid.toRows)
private def box30129_13_gram51_run0 : Option (Grid 12) := box30129_13_gram51_run0Rows.map Grid.ofRows
private theorem box30129_13_gram51_run0_eq : (box30129_13_gram45_right.bind (run row30129Orientation.signs 27 0x42b8215486b5b265b2946582312042b8b29442b886b5b265b2946582425142b886b5b2652194a682658242b8b2a886b5a285b2656582)) = box30129_13_gram51_run0 := by decide +kernel

private theorem box30129_13_gram51_run : box30129_13_gram45_right.bind (run row30129Orientation.signs 27 0x42b8215486b5b265b2946582312042b8b29442b886b5b265b2946582425142b886b5b2652194a682658242b8b2a886b5a285b2656582) = box30129_13_gram51_run0 :=
  box30129_13_gram51_run0_eq

private def box30129_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram51_run0 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram51_left : Option (Grid 12) := box30129_13_gram51_leftRows.map Grid.ofRows
private theorem box30129_13_gram51_left_eq : splitChild? row30129Orientation.signs box30129_13_gram51_run0 0 0 5 8 (-99360185795851) false = box30129_13_gram51_left := by decide +kernel

private def box30129_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram51_run0 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram51_right : Option (Grid 12) := box30129_13_gram51_rightRows.map Grid.ofRows
private theorem box30129_13_gram51_right_eq : splitChild? row30129Orientation.signs box30129_13_gram51_run0 0 0 5 8 (-99360185795851) true = box30129_13_gram51_right := by decide +kernel

private def box30129_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram51_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061b572a57195608521546073706365828052605276425042645175415041712042b886b564b572a57195b265b2947564726460737063658240626152605276426451504142b886b564b572a5b265756472647654658240626152654260326451321042b886b564b561b5b265b19472842154658261523120321064b842b861b8b5a8b2a886b5b485a285b185215465828152615231203210))).map Grid.toRows)
private def box30129_13_gram52_run0 : Option (Grid 12) := box30129_13_gram52_run0Rows.map Grid.ofRows
private theorem box30129_13_gram52_run0_eq : (box30129_13_gram51_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061b572a57195608521546073706365828052605276425042645175415041712042b886b564b572a57195b265b2947564726460737063658240626152605276426451504142b886b564b572a5b265756472647654658240626152654260326451321042b886b564b561b5b265b19472842154658261523120321064b842b861b8b5a8b2a886b5b485a285b185215465828152615231203210)) = box30129_13_gram52_run0 := by decide +kernel

private def box30129_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram52_run0.bind (run row30129Orientation.signs 32 0x6021217071206120721061b572a57195608521546073706365828052605276425042645175415041712042b886b564b572a57195b265b2947564726460737063658240626152605276426451504142b886b564b572a5b26575647264765465824062))).map Grid.toRows)
private def box30129_13_gram52_run32 : Option (Grid 12) := box30129_13_gram52_run32Rows.map Grid.ofRows
private theorem box30129_13_gram52_run32_eq : (box30129_13_gram52_run0.bind (run row30129Orientation.signs 32 0x6021217071206120721061b572a57195608521546073706365828052605276425042645175415041712042b886b564b572a57195b265b2947564726460737063658240626152605276426451504142b886b564b572a5b26575647264765465824062)) = box30129_13_gram52_run32 := by decide +kernel

private def box30129_13_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram52_run32.bind (run row30129Orientation.signs 17 0x6021217071206120721061b572a57195608521546073706365828052605276425042))).map Grid.toRows)
private def box30129_13_gram52_run64 : Option (Grid 12) := box30129_13_gram52_run64Rows.map Grid.ofRows
private theorem box30129_13_gram52_run64_eq : (box30129_13_gram52_run32.bind (run row30129Orientation.signs 17 0x6021217071206120721061b572a57195608521546073706365828052605276425042)) = box30129_13_gram52_run64 := by decide +kernel

private theorem box30129_13_gram52_run : box30129_13_gram51_left.bind (run row30129Orientation.signs 81 0x6021217071206120721061b572a57195608521546073706365828052605276425042645175415041712042b886b564b572a57195b265b2947564726460737063658240626152605276426451504142b886b564b572a5b265756472647654658240626152654260326451321042b886b564b561b5b265b19472842154658261523120321064b842b861b8b5a8b2a886b5b485a285b185215465828152615231203210) = box30129_13_gram52_run64 :=
  run_from_eq row30129Orientation.signs 32 49 0x6021217071206120721061b572a57195608521546073706365828052605276425042645175415041712042b886b564b572a57195b265b2947564726460737063658240626152605276426451504142b886b564b572a5b265756472647654658240626152654260326451321042b886b564b561b5b265b19472842154658261523120321064b842b861b8b5a8b2a886b5b485a285b185215465828152615231203210 box30129_13_gram52_run0_eq (run_from_eq row30129Orientation.signs 32 17 0x6021217071206120721061b572a57195608521546073706365828052605276425042645175415041712042b886b564b572a57195b265b2947564726460737063658240626152605276426451504142b886b564b572a5b26575647264765465824062 box30129_13_gram52_run32_eq (box30129_13_gram52_run64_eq))

def box30129_13_gram52 : Tree 12 := .close 81 0x6021217071206120721061b572a57195608521546073706365828052605276425042645175415041712042b886b564b572a57195b265b2947564726460737063658240626152605276426451504142b886b564b572a5b265756472647654658240626152654260326451321042b886b564b561b5b265b19472842154658261523120321064b842b861b8b5a8b2a886b5b485a285b185215465828152615231203210
private theorem box30129_13_gram52_checked : box30129_13_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram52_run (by decide +kernel)

private def box30129_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram51_right.bind (run row30129Orientation.signs 32 0x2170721072a571952154706375417120721042b872a571956085b265b2947564215470636582805260527642504264515041712064b886b572a575647264716370636582406286526152605276426451504164b842b886b561b572a57195b265b2947564658240628652615260326451321064b842b886b5b265215465823120321061baa6b842b8b2a886b5ba85a285215465828652615231203210))).map Grid.toRows)
private def box30129_13_gram53_run0 : Option (Grid 12) := box30129_13_gram53_run0Rows.map Grid.ofRows
private theorem box30129_13_gram53_run0_eq : (box30129_13_gram51_right.bind (run row30129Orientation.signs 32 0x2170721072a571952154706375417120721042b872a571956085b265b2947564215470636582805260527642504264515041712064b886b572a575647264716370636582406286526152605276426451504164b842b886b561b572a57195b265b2947564658240628652615260326451321064b842b886b5b265215465823120321061baa6b842b8b2a886b5ba85a285215465828652615231203210)) = box30129_13_gram53_run0 := by decide +kernel

private def box30129_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram53_run0.bind (run row30129Orientation.signs 32 0x2170721072a571952154706375417120721042b872a571956085b265b2947564215470636582805260527642504264515041712064b886b572a575647264716370636582406286526152605276426451504164b842b886b561b572a5))).map Grid.toRows)
private def box30129_13_gram53_run32 : Option (Grid 12) := box30129_13_gram53_run32Rows.map Grid.ofRows
private theorem box30129_13_gram53_run32_eq : (box30129_13_gram53_run0.bind (run row30129Orientation.signs 32 0x2170721072a571952154706375417120721042b872a571956085b265b2947564215470636582805260527642504264515041712064b886b572a575647264716370636582406286526152605276426451504164b842b886b561b572a5)) = box30129_13_gram53_run32 := by decide +kernel

private def box30129_13_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram53_run32.bind (run row30129Orientation.signs 14 0x2170721072a571952154706375417120721042b872a571956085b265))).map Grid.toRows)
private def box30129_13_gram53_run64 : Option (Grid 12) := box30129_13_gram53_run64Rows.map Grid.ofRows
private theorem box30129_13_gram53_run64_eq : (box30129_13_gram53_run32.bind (run row30129Orientation.signs 14 0x2170721072a571952154706375417120721042b872a571956085b265)) = box30129_13_gram53_run64 := by decide +kernel

private theorem box30129_13_gram53_run : box30129_13_gram51_right.bind (run row30129Orientation.signs 78 0x2170721072a571952154706375417120721042b872a571956085b265b2947564215470636582805260527642504264515041712064b886b572a575647264716370636582406286526152605276426451504164b842b886b561b572a57195b265b2947564658240628652615260326451321064b842b886b5b265215465823120321061baa6b842b8b2a886b5ba85a285215465828652615231203210) = box30129_13_gram53_run64 :=
  run_from_eq row30129Orientation.signs 32 46 0x2170721072a571952154706375417120721042b872a571956085b265b2947564215470636582805260527642504264515041712064b886b572a575647264716370636582406286526152605276426451504164b842b886b561b572a57195b265b2947564658240628652615260326451321064b842b886b5b265215465823120321061baa6b842b8b2a886b5ba85a285215465828652615231203210 box30129_13_gram53_run0_eq (run_from_eq row30129Orientation.signs 32 14 0x2170721072a571952154706375417120721042b872a571956085b265b2947564215470636582805260527642504264515041712064b886b572a575647264716370636582406286526152605276426451504164b842b886b561b572a5 box30129_13_gram53_run32_eq (box30129_13_gram53_run64_eq))

def box30129_13_gram53 : Tree 12 := .close 78 0x2170721072a571952154706375417120721042b872a571956085b265b2947564215470636582805260527642504264515041712064b886b572a575647264716370636582406286526152605276426451504164b842b886b561b572a57195b265b2947564658240628652615260326451321064b842b886b5b265215465823120321061baa6b842b8b2a886b5ba85a285215465828652615231203210
private theorem box30129_13_gram53_checked : box30129_13_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram53_run (by decide +kernel)

def box30129_13_gram51 : Tree 12 := .split 27 0x42b8215486b5b265b2946582312042b8b29442b886b5b265b2946582425142b886b5b2652194a682658242b8b2a886b5a285b2656582 5 8 (-99360185795851) box30129_13_gram52 box30129_13_gram53
private theorem box30129_13_gram51_checked : box30129_13_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram51_run box30129_13_gram51_left_eq box30129_13_gram51_right_eq box30129_13_gram52_checked box30129_13_gram53_checked

def box30129_13_gram45 : Tree 12 := .split 0 0x0 2 8 (-157242713269558) box30129_13_gram46 box30129_13_gram51
private theorem box30129_13_gram45_checked : box30129_13_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram45_run box30129_13_gram45_left_eq box30129_13_gram45_right_eq box30129_13_gram46_checked box30129_13_gram51_checked

private def box30129_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram44_right.bind (run row30129Orientation.signs 6 0x81b5b19464b8b48575a49154))).map Grid.toRows)
private def box30129_13_gram54_run0 : Option (Grid 12) := box30129_13_gram54_run0Rows.map Grid.ofRows
private theorem box30129_13_gram54_run0_eq : (box30129_13_gram44_right.bind (run row30129Orientation.signs 6 0x81b5b19464b8b48575a49154)) = box30129_13_gram54_run0 := by decide +kernel

private theorem box30129_13_gram54_run : box30129_13_gram44_right.bind (run row30129Orientation.signs 6 0x81b5b19464b8b48575a49154) = box30129_13_gram54_run0 :=
  box30129_13_gram54_run0_eq

private def box30129_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram54_run0 0 0 2 8 (-157242713269558) false).map Grid.toRows)
private def box30129_13_gram54_left : Option (Grid 12) := box30129_13_gram54_leftRows.map Grid.ofRows
private theorem box30129_13_gram54_left_eq : splitChild? row30129Orientation.signs box30129_13_gram54_run0 0 0 2 8 (-157242713269558) false = box30129_13_gram54_left := by decide +kernel

private def box30129_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram54_run0 0 0 2 8 (-157242713269558) true).map Grid.toRows)
private def box30129_13_gram54_right : Option (Grid 12) := box30129_13_gram54_rightRows.map Grid.ofRows
private theorem box30129_13_gram54_right_eq : splitChild? row30129Orientation.signs box30129_13_gram54_run0 0 0 2 8 (-157242713269558) true = box30129_13_gram54_right := by decide +kernel

private def box30129_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram54_left.bind (run row30129Orientation.signs 21 0x61b886b56582614286b564b52194658242b886b5b26565828652425121bab2a886b5a285b26565828652))).map Grid.toRows)
private def box30129_13_gram55_run0 : Option (Grid 12) := box30129_13_gram55_run0Rows.map Grid.ofRows
private theorem box30129_13_gram55_run0_eq : (box30129_13_gram54_left.bind (run row30129Orientation.signs 21 0x61b886b56582614286b564b52194658242b886b5b26565828652425121bab2a886b5a285b26565828652)) = box30129_13_gram55_run0 := by decide +kernel

private theorem box30129_13_gram55_run : box30129_13_gram54_left.bind (run row30129Orientation.signs 21 0x61b886b56582614286b564b52194658242b886b5b26565828652425121bab2a886b5a285b26565828652) = box30129_13_gram55_run0 :=
  box30129_13_gram55_run0_eq

private def box30129_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram55_run0 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram55_left : Option (Grid 12) := box30129_13_gram55_leftRows.map Grid.ofRows
private theorem box30129_13_gram55_left_eq : splitChild? row30129Orientation.signs box30129_13_gram55_run0 0 0 5 8 (-99360185795851) false = box30129_13_gram55_left := by decide +kernel

private def box30129_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram55_run0 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram55_right : Option (Grid 12) := box30129_13_gram55_rightRows.map Grid.ofRows
private theorem box30129_13_gram55_right_eq : splitChild? row30129Orientation.signs box30129_13_gram55_run0 0 0 5 8 (-99360185795851) true = box30129_13_gram55_right := by decide +kernel

private def box30129_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram55_left.bind (run row30129Orientation.signs 12 0x86b161b881b686b581b561b5b165b594b1946152b4856582))).map Grid.toRows)
private def box30129_13_gram56_run0 : Option (Grid 12) := box30129_13_gram56_run0Rows.map Grid.ofRows
private theorem box30129_13_gram56_run0_eq : (box30129_13_gram55_left.bind (run row30129Orientation.signs 12 0x86b161b881b686b581b561b5b165b594b1946152b4856582)) = box30129_13_gram56_run0 := by decide +kernel

private theorem box30129_13_gram56_run : box30129_13_gram55_left.bind (run row30129Orientation.signs 12 0x86b161b881b686b581b561b5b165b594b1946152b4856582) = box30129_13_gram56_run0 :=
  box30129_13_gram56_run0_eq

def box30129_13_gram56 : Tree 12 := .close 12 0x86b161b881b686b581b561b5b165b594b1946152b4856582
private theorem box30129_13_gram56_checked : box30129_13_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram56_run (by decide +kernel)

private def box30129_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram55_right.bind (run row30129Orientation.signs 32 0x86b586b1b56161baa6b8b1a6a165b194816486526152a6b1a6b8b465a1656154658286526152645164b886b5a68565828652615286b5a6826582a6b886b5ba8565828652))).map Grid.toRows)
private def box30129_13_gram57_run0 : Option (Grid 12) := box30129_13_gram57_run0Rows.map Grid.ofRows
private theorem box30129_13_gram57_run0_eq : (box30129_13_gram55_right.bind (run row30129Orientation.signs 32 0x86b586b1b56161baa6b8b1a6a165b194816486526152a6b1a6b8b465a1656154658286526152645164b886b5a68565828652615286b5a6826582a6b886b5ba8565828652)) = box30129_13_gram57_run0 := by decide +kernel

private def box30129_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram57_run0.bind (run row30129Orientation.signs 2 0x86b586b1))).map Grid.toRows)
private def box30129_13_gram57_run32 : Option (Grid 12) := box30129_13_gram57_run32Rows.map Grid.ofRows
private theorem box30129_13_gram57_run32_eq : (box30129_13_gram57_run0.bind (run row30129Orientation.signs 2 0x86b586b1)) = box30129_13_gram57_run32 := by decide +kernel

private theorem box30129_13_gram57_run : box30129_13_gram55_right.bind (run row30129Orientation.signs 34 0x86b586b1b56161baa6b8b1a6a165b194816486526152a6b1a6b8b465a1656154658286526152645164b886b5a68565828652615286b5a6826582a6b886b5ba8565828652) = box30129_13_gram57_run32 :=
  run_from_eq row30129Orientation.signs 32 2 0x86b586b1b56161baa6b8b1a6a165b194816486526152a6b1a6b8b465a1656154658286526152645164b886b5a68565828652615286b5a6826582a6b886b5ba8565828652 box30129_13_gram57_run0_eq (box30129_13_gram57_run32_eq)

def box30129_13_gram57 : Tree 12 := .close 34 0x86b586b1b56161baa6b8b1a6a165b194816486526152a6b1a6b8b465a1656154658286526152645164b886b5a68565828652615286b5a6826582a6b886b5ba8565828652
private theorem box30129_13_gram57_checked : box30129_13_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram57_run (by decide +kernel)

def box30129_13_gram55 : Tree 12 := .split 21 0x61b886b56582614286b564b52194658242b886b5b26565828652425121bab2a886b5a285b26565828652 5 8 (-99360185795851) box30129_13_gram56 box30129_13_gram57
private theorem box30129_13_gram55_checked : box30129_13_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram55_run box30129_13_gram55_left_eq box30129_13_gram55_right_eq box30129_13_gram56_checked box30129_13_gram57_checked

private def box30129_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram54_right.bind (run row30129Orientation.signs 32 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642504250b1645172303120321042b886b5b165b0547063b06240626152b0526052764250b1405164b5b265b165b29461546582b0626152b05250426032645150213120321042b861b886b5b26572a4b29421946582a452615261423120321042b886b5b265b294219465824251312021ba42b8b2a886b564b572a5a285b2656582))).map Grid.toRows)
private def box30129_13_gram58_run0 : Option (Grid 12) := box30129_13_gram58_run0Rows.map Grid.ofRows
private theorem box30129_13_gram58_run0_eq : (box30129_13_gram54_right.bind (run row30129Orientation.signs 32 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642504250b1645172303120321042b886b5b165b0547063b06240626152b0526052764250b1405164b5b265b165b29461546582b0626152b05250426032645150213120321042b861b886b5b26572a4b29421946582a452615261423120321042b886b5b265b294219465824251312021ba42b8b2a886b564b572a5a285b2656582)) = box30129_13_gram58_run0 := by decide +kernel

private def box30129_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram58_run0.bind (run row30129Orientation.signs 32 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642504250b1645172303120321042b886b5b165b0547063b06240626152b0526052764250b1405164b5b265b165b29461546582b0626152b0525042603264515021))).map Grid.toRows)
private def box30129_13_gram58_run32 : Option (Grid 12) := box30129_13_gram58_run32Rows.map Grid.ofRows
private theorem box30129_13_gram58_run32_eq : (box30129_13_gram58_run0.bind (run row30129Orientation.signs 32 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642504250b1645172303120321042b886b5b165b0547063b06240626152b0526052764250b1405164b5b265b165b29461546582b0626152b0525042603264515021)) = box30129_13_gram58_run32 := by decide +kernel

private def box30129_13_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram58_run32.bind (run row30129Orientation.signs 32 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642))).map Grid.toRows)
private def box30129_13_gram58_run64 : Option (Grid 12) := box30129_13_gram58_run64Rows.map Grid.ofRows
private theorem box30129_13_gram58_run64_eq : (box30129_13_gram58_run32.bind (run row30129Orientation.signs 32 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642)) = box30129_13_gram58_run64 := by decide +kernel

private def box30129_13_gram58_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram58_run64.bind (run row30129Orientation.signs 3 0x402121702150))).map Grid.toRows)
private def box30129_13_gram58_run96 : Option (Grid 12) := box30129_13_gram58_run96Rows.map Grid.ofRows
private theorem box30129_13_gram58_run96_eq : (box30129_13_gram58_run64.bind (run row30129Orientation.signs 3 0x402121702150)) = box30129_13_gram58_run96 := by decide +kernel

private theorem box30129_13_gram58_run : box30129_13_gram54_right.bind (run row30129Orientation.signs 99 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642504250b1645172303120321042b886b5b165b0547063b06240626152b0526052764250b1405164b5b265b165b29461546582b0626152b05250426032645150213120321042b861b886b5b26572a4b29421946582a452615261423120321042b886b5b265b294219465824251312021ba42b8b2a886b564b572a5a285b2656582) = box30129_13_gram58_run96 :=
  run_from_eq row30129Orientation.signs 32 67 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642504250b1645172303120321042b886b5b165b0547063b06240626152b0526052764250b1405164b5b265b165b29461546582b0626152b05250426032645150213120321042b861b886b5b26572a4b29421946582a452615261423120321042b886b5b265b294219465824251312021ba42b8b2a886b564b572a5a285b2656582 box30129_13_gram58_run0_eq (run_from_eq row30129Orientation.signs 32 35 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642504250b1645172303120321042b886b5b165b0547063b06240626152b0526052764250b1405164b5b265b165b29461546582b0626152b0525042603264515021 box30129_13_gram58_run32_eq (run_from_eq row30129Orientation.signs 32 3 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642 box30129_13_gram58_run64_eq (box30129_13_gram58_run96_eq)))

def box30129_13_gram58 : Tree 12 := .close 99 0x4021217021507120721042b872a571957063405276426042504250b16451758072306120321064b560b5b265b165b294b05470636582b0628062406280526052405287427642504250b1645172303120321042b886b5b165b0547063b06240626152b0526052764250b1405164b5b265b165b29461546582b0626152b05250426032645150213120321042b861b886b5b26572a4b29421946582a452615261423120321042b886b5b265b294219465824251312021ba42b8b2a886b564b572a5a285b2656582
private theorem box30129_13_gram58_checked : box30129_13_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram58_run (by decide +kernel)

def box30129_13_gram54 : Tree 12 := .split 6 0x81b5b19464b8b48575a49154 2 8 (-157242713269558) box30129_13_gram55 box30129_13_gram58
private theorem box30129_13_gram54_checked : box30129_13_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram54_run box30129_13_gram54_left_eq box30129_13_gram54_right_eq box30129_13_gram55_checked box30129_13_gram58_checked

def box30129_13_gram44 : Tree 12 := .split 3 0xba85b1858652 4 5 (95829129543431) box30129_13_gram45 box30129_13_gram54
private theorem box30129_13_gram44_checked : box30129_13_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram44_run box30129_13_gram44_left_eq box30129_13_gram44_right_eq box30129_13_gram45_checked box30129_13_gram54_checked

def box30129_13_gram42 : Tree 12 := .split 0 0x0 5 8 (-112154747085334) box30129_13_gram43 box30129_13_gram44
theorem box30129_13_gram42_checked : box30129_13_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram42_run box30129_13_gram42_left_eq box30129_13_gram42_right_eq box30129_13_gram43_checked box30129_13_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
